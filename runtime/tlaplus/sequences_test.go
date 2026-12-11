package tlaplus

import "testing"

// asInts reads a sequence back through the public accessors, so that tests
// assert on observable contents rather than on the underlying slice and its
// unused slot.
func asInts(s Seq[Int]) []Int {
	out := make([]Int, 0, ToInt(Len(s)))
	for i := 1; i <= ToInt(Len(s)); i++ {
		out = append(out, SeqIndex(s, MkInt(i)))
	}
	return out
}

func TestSeqBasics(t *testing.T) {
	s := intSeq(10, 20, 30)

	if !eqInt(Len(s), 3) {
		t.Errorf("Len = %v, want 3", Len(s))
	}
	if got := Head(s); !eqInt(got, 10) {
		t.Errorf("Head = %v, want 10", got)
	}
	for i, want := range []int{10, 20, 30} {
		if got := SeqIndex(s, MkInt(i+1)); !eqInt(got, want) {
			t.Errorf("s[%d] = %v, want %d", i+1, got, want)
		}
	}
}

// TestSeqEmpty covers the zero value, which has to be a usable empty sequence
// so that a generated `var s Seq[T]` needs no initialization.
func TestSeqEmpty(t *testing.T) {
	var zero Seq[Int]
	if !eqInt(Len(zero), 0) {
		t.Errorf("Len of the zero value = %v, want 0", Len(zero))
	}
	if !eqInt(Len(intSeq()), 0) {
		t.Errorf("Len of MkSeq() = %v, want 0", Len(intSeq()))
	}
	if got := asInts(Append(zero, MkInt(1))); !intsEqual(got, ints(1)) {
		t.Errorf("Append onto the zero value = %v, want [1]", got)
	}
}

// TestSeqOneIndexed pins the indexing convention: index 1 is the first element,
// and neither 0 nor Len+1 is readable.
func TestSeqOneIndexed(t *testing.T) {
	s := intSeq(7, 8)
	for _, i := range []int{-1, 0, 3, 99} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("s[%d] did not panic", i)
				}
			}()
			SeqIndex(s, MkInt(i))
		}()
	}
}

// seqWithSpareCapacity builds <<elems...>> in an array with room left over.
//
// Without this the aliasing tests below prove nothing: MkSeq tends to leave a
// sequence exactly full, so reslicing it in Tail yields len == cap and any
// append reallocates whether or not it was asked to copy. Spare capacity is
// what gives an in-place append somewhere to write, and so what makes the
// hazard observable.
func seqWithSpareCapacity(ns ...int) Seq[Int] {
	var unused Int
	s := make(Seq[Int], 0, len(ns)+8)
	return append(append(s, unused), ints(ns...)...)
}

func TestSeqUpdate(t *testing.T) {
	s := intSeq(10, 20, 30)
	got := SeqUpdate(s, MkInt(2), MkInt(99))

	if want := ints(10, 99, 30); !intsEqual(asInts(got), want) {
		t.Errorf("[s EXCEPT ![2] = 99] = %v, want %v", asInts(got), want)
	}
	if want := ints(10, 20, 30); !intsEqual(asInts(s), want) {
		t.Errorf("SeqUpdate mutated its input: %v, want %v", asInts(s), want)
	}

	// Both ends, since an off-by-one in the bounds check would only show there.
	if got := asInts(SeqUpdate(s, MkInt(1), MkInt(0))); !eqInt(got[0], 0) {
		t.Errorf("updating index 1 gave %v", got)
	}
	if got := asInts(SeqUpdate(s, MkInt(3), MkInt(0))); !eqInt(got[2], 0) {
		t.Errorf("updating index Len gave %v", got)
	}
}

// TestSeqUpdateOutOfBounds checks that the unused slot is not reachable by
// writing to it, the mirror of TestSeqOneIndexed's read case.
func TestSeqUpdateOutOfBounds(t *testing.T) {
	s := intSeq(7, 8)
	for _, i := range []int{-1, 0, 3, 99} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("SeqUpdate at index %d did not panic", i)
				}
			}()
			SeqUpdate(s, MkInt(i), MkInt(0))
		}()
	}
}

// TestSeqUpdateDoesNotAliasTail is SeqUpdate's version of the property Append
// has: a sequence produced by Tail shares its array with the original, so
// writing through one must not be visible in the other.
func TestSeqUpdateDoesNotAliasTail(t *testing.T) {
	s := seqWithSpareCapacity(1, 2, 3)
	tail := Tail(s)

	updated := SeqUpdate(tail, MkInt(1), MkInt(99))

	if got := asInts(s); !intsEqual(got, ints(1, 2, 3)) {
		t.Errorf("SeqUpdate on a tail wrote through to the original: %v", got)
	}
	if got := asInts(tail); !intsEqual(got, ints(2, 3)) {
		t.Errorf("SeqUpdate mutated the sequence it updated: %v", got)
	}
	if got := asInts(updated); !intsEqual(got, ints(99, 3)) {
		t.Errorf("SeqUpdate = %v, want [99 3]", got)
	}
}

// TestTailSharesWithoutAliasing is the property Tail's reslicing depends on:
// dropping the head is a view onto the same array, so Append must not write
// into it.
func TestTailSharesWithoutAliasing(t *testing.T) {
	s := seqWithSpareCapacity(1, 2, 3)
	tail := Tail(s)
	if cap(tail) <= len(tail) {
		t.Fatalf("test is vacuous: tail has no spare capacity (len %d, cap %d)", len(tail), cap(tail))
	}

	if got := asInts(tail); !intsEqual(got, ints(2, 3)) {
		t.Fatalf("Tail = %v, want [2 3]", got)
	}

	// tail has spare capacity in s's array; appending must not overwrite it.
	appended := Append(tail, MkInt(99))
	if got := asInts(tail); !intsEqual(got, ints(2, 3)) {
		t.Errorf("Append mutated the sequence it appended to: %v", got)
	}
	if got := asInts(s); !intsEqual(got, ints(1, 2, 3)) {
		t.Errorf("Append wrote through a shared backing array: s = %v", got)
	}
	if got := asInts(appended); !intsEqual(got, ints(2, 3, 99)) {
		t.Errorf("Append = %v, want [2 3 99]", got)
	}

	// Two appends onto the same sequence must not see each other.
	a, b := Append(tail, MkInt(1)), Append(tail, MkInt(2))
	if !eqInt(asInts(a)[2], 1) || !eqInt(asInts(b)[2], 2) {
		t.Errorf("two appends onto one sequence interfered: %v and %v", asInts(a), asInts(b))
	}
}

// TestTailRepeatedly walks a sequence down to empty, checking the index shift
// holds at every step rather than only the first.
func TestTailRepeatedly(t *testing.T) {
	s := intSeq(1, 2, 3, 4)
	for want := 1; want <= 4; want++ {
		if got := Head(s); !eqInt(got, want) {
			t.Fatalf("Head = %v, want %d", got, want)
		}
		if got := Len(s); !eqInt(got, 5-want) {
			t.Fatalf("Len = %v, want %d", got, 5-want)
		}
		s = Tail(s)
	}
	if !eqInt(Len(s), 0) {
		t.Errorf("Len after exhausting the sequence = %v, want 0", Len(s))
	}
}

// TestConcat covers the ordering of the two operands, both kinds of empty
// sequence on either side, and that neither operand is written through.
func TestConcat(t *testing.T) {
	var zero Seq[Int]
	for _, c := range []struct {
		name string
		s, u Seq[Int]
		want []Int
	}{
		{"both non-empty", intSeq(1, 2), intSeq(3, 4, 5), ints(1, 2, 3, 4, 5)},
		{"empty left", intSeq(), intSeq(3), ints(3)},
		{"empty right", intSeq(1), intSeq(), ints(1)},
		{"zero value left", zero, intSeq(3), ints(3)},
		{"zero value right", intSeq(1), zero, ints(1)},
		{"both zero value", zero, zero, ints()},
	} {
		t.Run(c.name, func(t *testing.T) {
			if got := asInts(Concat(c.s, c.u)); !intsEqual(got, c.want) {
				t.Errorf("Concat = %v, want %v", got, c.want)
			}
		})
	}

	s := seqWithSpareCapacity(1, 2)
	_ = Concat(s, intSeq(9))
	if got := asInts(Append(s, MkInt(3))); !intsEqual(got, ints(1, 2, 3)) {
		t.Errorf("Concat wrote through its left operand's spare capacity: %v", got)
	}
	if got := asInts(s); !intsEqual(got, ints(1, 2)) {
		t.Errorf("Concat mutated its left operand: %v", got)
	}
}

// TestSubSeq covers the inclusive bounds, the whole sequence, a single
// element, and n < m giving the empty sequence even with both indices out of
// range.
func TestSubSeq(t *testing.T) {
	s := intSeq(10, 20, 30, 40)
	var zero Seq[Int]
	for _, c := range []struct {
		name string
		s    Seq[Int]
		m, n int
		want []Int
	}{
		{"middle", s, 2, 3, ints(20, 30)},
		{"whole", s, 1, 4, ints(10, 20, 30, 40)},
		{"single", s, 4, 4, ints(40)},
		{"n < m", s, 3, 2, ints()},
		{"n < m out of range", s, 9, -3, ints()},
		{"n < m on the zero value", zero, 1, 0, ints()},
	} {
		t.Run(c.name, func(t *testing.T) {
			if got := asInts(SubSeq(c.s, MkInt(c.m), MkInt(c.n))); !intsEqual(got, c.want) {
				t.Errorf("SubSeq(%d, %d) = %v, want %v", c.m, c.n, got, c.want)
			}
		})
	}

	// A subsequence shares s's backing array, so Append onto it must not
	// overwrite s's later elements.
	mid := SubSeq(s, MkInt(1), MkInt(2))
	_ = Append(mid, MkInt(99))
	if got := asInts(s); !intsEqual(got, ints(10, 20, 30, 40)) {
		t.Errorf("Append onto a SubSeq wrote through to s: %v", got)
	}
}

func TestSubSeqOutOfBoundsPanics(t *testing.T) {
	s := intSeq(1, 2, 3)
	for name, mn := range map[string][2]int{
		"m below 1":   {0, 2},
		"n above Len": {2, 4},
		"empty s":     {1, 1},
	} {
		t.Run(name, func(t *testing.T) {
			defer func() {
				if recover() == nil {
					t.Errorf("SubSeq(%d, %d) did not panic", mn[0], mn[1])
				}
			}()
			src := s
			if name == "empty s" {
				src = intSeq()
			}
			SubSeq(src, MkInt(mn[0]), MkInt(mn[1]))
		})
	}
}

// TestSeqSet covers membership over a finite and an infinite base set, and
// Seq({}) being the finite set {<<>>} rather than a predicate set.
func TestSeqSet(t *testing.T) {
	seqs := SeqSet(IntOrd, intSet(1, 2))
	for _, c := range []struct {
		s    Seq[Int]
		want bool
	}{
		{intSeq(), true},
		{intSeq(1, 2, 1), true},
		{intSeq(1, 3), false},
	} {
		if got := SetIn(SeqOrd(IntOrd), seqs, c.s); got != c.want {
			t.Errorf("%v \\in Seq({1, 2}) = %v, want %v", asInts(c.s), got, c.want)
		}
	}

	overNat := SeqSet(IntOrd, NatSet())
	if !SetIn(SeqOrd(IntOrd), overNat, intSeq(0, 5)) {
		t.Errorf("<<0, 5>> \\notin Seq(Nat)")
	}
	if SetIn(SeqOrd(IntOrd), overNat, intSeq(-1)) {
		t.Errorf("<<-1>> \\in Seq(Nat)")
	}

	empty := SeqSet(IntOrd, intSet())
	if got := Cardinality(empty); !eqInt(got, 1) {
		t.Errorf("Cardinality(Seq({})) = %v, want 1", got)
	}
	if !SetIn(SeqOrd(IntOrd), empty, intSeq()) {
		t.Errorf("<<>> \\notin Seq({})")
	}

	defer func() {
		if recover() == nil {
			t.Errorf("Cardinality(Seq({1, 2})) did not panic")
		}
	}()
	Cardinality(seqs)
}

// TestSelectSeq covers order preservation, repeated elements, nothing and
// everything selected, and the zero value.
func TestSelectSeq(t *testing.T) {
	even := func(x Int) Bool { return Bool(eqInt(Mod(x, MkInt(2)), 0)) }
	var zero Seq[Int]
	for _, c := range []struct {
		name string
		s    Seq[Int]
		want []Int
	}{
		{"mixed", intSeq(4, 1, 2, 2, 7, 6), ints(4, 2, 2, 6)},
		{"none selected", intSeq(1, 3), ints()},
		{"all selected", intSeq(2, 4), ints(2, 4)},
		{"empty", intSeq(), ints()},
		{"zero value", zero, ints()},
	} {
		t.Run(c.name, func(t *testing.T) {
			if got := asInts(SelectSeq(c.s, even)); !intsEqual(got, c.want) {
				t.Errorf("SelectSeq = %v, want %v", got, c.want)
			}
		})
	}
}

func TestHeadTailEmptyPanics(t *testing.T) {
	for name, f := range map[string]func(){
		"Head": func() { Head(Seq[Int]{}) },
		"Tail": func() { Tail(Seq[Int]{}) },
	} {
		t.Run(name, func(t *testing.T) {
			defer func() {
				if recover() == nil {
					t.Errorf("%s of the empty sequence did not panic", name)
				}
			}()
			f()
		})
	}
}

func TestSeqEq(t *testing.T) {
	if !SeqEq(IntOrd, intSeq(1, 2), intSeq(1, 2)) {
		t.Errorf("<<1,2>> /= <<1,2>>")
	}
	// Order matters, unlike sets.
	if SeqEq(IntOrd, intSeq(1, 2), intSeq(2, 1)) {
		t.Errorf("<<1,2>> = <<2,1>>, want false")
	}
	if SeqEq(IntOrd, intSeq(1, 2), intSeq(1, 2, 3)) {
		t.Errorf("<<1,2>> = <<1,2,3>>, want false")
	}
	if !SeqEq(IntOrd, Seq[Int]{}, intSeq()) {
		t.Errorf("the two spellings of the empty sequence are not equal")
	}
	// Equality must ignore the unused slot.
	if !SeqEq(IntOrd, Seq[Int](ints(99, 1, 2)), intSeq(1, 2)) {
		t.Errorf("equality observed the unused slot")
	}
}

func TestSeqCmp(t *testing.T) {
	cases := []struct {
		a, b Seq[Int]
		want int
	}{
		{intSeq(1, 2), intSeq(1, 2), 0},
		{intSeq(1, 2), intSeq(1, 3), -1},
		{intSeq(1, 3), intSeq(1, 2), 1},
		{intSeq(1), intSeq(1, 2), -1},
		{intSeq(1, 2), intSeq(1), 1},
		{Seq[Int]{}, intSeq(1), -1},
		{Seq[Int]{}, Seq[Int]{}, 0},
	}
	for _, c := range cases {
		got := SeqCmp(IntOrd, c.a, c.b)
		if (got < 0) != (c.want < 0) || (got > 0) != (c.want > 0) {
			t.Errorf("SeqCmp(%v, %v) = %d, want sign of %d", asInts(c.a), asInts(c.b), got, c.want)
		}
	}
}

// TestSeqOrdNests checks that a sequence can be a set element, which needed a
// hand-written named type with delegating methods under the interface design
// and is now a composed dictionary.
func TestSeqOrdNests(t *testing.T) {
	seqOrd := SeqOrd(IntOrd)

	s := MkSet(seqOrd, intSeq(2), intSeq(1, 2), intSeq(2))
	if len(s.elems) != 2 {
		t.Fatalf("{<<2>>, <<1,2>>, <<2>>} has %d elements, want 2", len(s.elems))
	}
	// Sorted lexicographically, so <<1,2>> comes first.
	if !SeqEq(IntOrd, s.elems[0], intSeq(1, 2)) {
		t.Errorf("the set's minimum is %v, want <<1,2>>", asInts(s.elems[0]))
	}
	if !SetIn(seqOrd, s, intSeq(2)) {
		t.Errorf("<<2>> \\notin {<<1,2>>, <<2>>}")
	}
	// Equality must ignore the unused slot here too, since membership goes
	// through the same dictionary.
	if !SetIn(seqOrd, s, Seq[Int](ints(99, 2))) {
		t.Errorf("membership observed the unused slot")
	}
}

// TestSeqOfSets composes the two container dictionaries the other way round,
// which is the case a nesting bug that special-cases one depth would miss.
func TestSeqOfSets(t *testing.T) {
	setOrd := SetOrd(IntOrd)
	a := MkSeq(intSet(1, 2), intSet(3))
	b := MkSeq(intSet(2, 1), intSet(3))

	if !SeqEq(setOrd, a, b) {
		t.Errorf("<<{1,2}, {3}>> /= <<{2,1}, {3}>>")
	}
	if SeqEq(setOrd, a, MkSeq(intSet(1, 2), intSet(4))) {
		t.Errorf("<<{1,2}, {3}>> = <<{1,2}, {4}>>, want false")
	}
}

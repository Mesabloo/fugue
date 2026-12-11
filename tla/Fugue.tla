------------------------------- MODULE Fugue -------------------------------
\* The operators a specification gets from `EXTENDS Fugue`, the compiler's own module. It has no
\* counterpart among TLA+'s standard modules.
\*
\* This file is for reading. The compiler never loads it: `Fugue` is built into the compiler, and
\* `EXTENDS Fugue` always means that built-in module. The compiler does not search for a file named
\* `Fugue.tla` at all, so this file can sit beside a specification or on a `-I` path, where other
\* tools find it. A module of your own named `Fugue` is therefore never used by the compiler.
\*
\* The definitions below are ordinary TLA+, so this file can also stand in for `Fugue` when a
\* specification is checked with TLC or Apalache. The compiler ignores them: each operator is
\* compiled to the Go runtime's own implementation. The `@type` annotation above each operator
\* gives the type the compiler checks its uses against.
\*
\* `EXTENDS Fugue` also brings everything in `Naturals` into scope, so `1 .. n` is writable without
\* a separate `EXTENDS Naturals`.

EXTENDS Naturals

-----------------------------------------------------------------------------
\* The order on addresses.
\*
\* `Address` is the type of process identities. Beyond these four operators, the only operation on
\* it is equality. The order is a strict total order, fixed for the whole run of a program, and
\* otherwise left unspecified: it is whatever the `Lt` method of the Go runtime's `Address`
\* interface implements, so a specification may assume nothing about it beyond its being total. That
\* is why `\prec` is a constant parameter here rather than a definition. To check a specification
\* with TLC, give it a value in the model.
\*
\* The generated program relies on this order even when a specification never mentions it: sets of
\* addresses are kept sorted, and `CHOOSE` over addresses picks the least one that qualifies.

CONSTANT
    \* @type: (Address, Address) => Bool;
    _ \prec _

\* @type: (Address, Address) => Bool;
a \preceq b == ~(b \prec a)

\* @type: (Address, Address) => Bool;
a \succ b == b \prec a

\* @type: (Address, Address) => Bool;
a \succeq b == ~(a \prec b)

-----------------------------------------------------------------------------
\* Sequence and function constructors.
\*
\* A sequence can be used wherever a function from `Int` is expected, but the compiler converts
\* nothing the other way: neither a function into a sequence, nor a set of pairs into a function.
\* These operators make those conversions, and build a sequence from an operator.
\*
\* `FunAsSeq` and `SetAsFun` are partial. A call to either raises warning W0008 (`-Wunsafe`), and
\* the generated program aborts if its precondition fails at run time. `MkSeq` is total and raises
\* no warning.

\* The sequence whose elements are `F(1)`, ..., `F(N)`; the empty sequence when `N` is at most 0.
\* @type: (Int, (Int) => a) => Seq(a);
MkSeq(N, F(_)) == [i \in 1 .. N |-> F(i)]

\* `f` read as a sequence. Defined only when `DOMAIN f = 1 .. n` for some `n`.
\* @type: (Int -> a) => Seq(a);
FunAsSeq(f) == f

\* The set of pairs `S` read as a function, mapping each first component to its second. Defined
\* only when no two pairs in `S` share a first component.
\* @type: (Set(<<a, b>>)) => (a -> b);
SetAsFun(S) ==
    [x \in {p[1] : p \in S} |-> (CHOOSE p \in S : p[1] = x)[2]]

=============================================================================

---- MODULE AcceptSequencesAllOperatorsGoCodegen ----
\* Expect: accepted, all the way through Go code generation and `go build`. Exercises every
\* `Sequences` operator past `Len`/`Head`/`Tail`/`Append`: `\o` (in both of its spellings, `\o` and
\* `\circ`, which name one operator, and with an empty sequence literal on either side), `SubSeq`
\* (including `n < m`), `SelectSeq` (whose `Test` argument is an ordinary operator reference
\* compiled to a plain Go function), and `Seq`, an infinite set used only for membership, the way
\* `Nat` can be.

EXTENDS Sequences, Naturals

CONSTANTS
    \* @type: Set(Address);
    Nodes

\* @type: (Int) => Bool;
IsEven(i) == i % 2 = 0

(*--algorithm AcceptSequencesAllOperatorsGoCodegen {
    process (node \in Nodes)
        variables
            \* @type: Seq(Int);
            s = <<1, 2>>,
            \* @type: Seq(Int);
            t = <<3, 4>>,
            \* @type: Seq(Int);
            joined = <<>>,
            \* @type: Seq(Int);
            middle = <<>>,
            \* @type: Seq(Int);
            evens = <<>>,
            \* @type: Bool;
            inSeq = FALSE;
    {
    p1: joined := <<>> \o s \circ t \o <<5>> \o <<>>;
    p2: middle := SubSeq(joined, 2, 4);
        evens := SelectSeq(joined, IsEven);
    p3: inSeq := middle \in Seq(1 .. 4);
        assert Len(SubSeq(joined, 3, 2)) = 0;
        assert Len(joined) = 5 /\ middle = <<2, 3, 4>> /\ evens = <<2, 4>> /\ inSeq;
        goto Done;
    }
}*)
====

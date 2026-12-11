---- MODULE AcceptMixedSpellingOperatorChains ----
\* Expect: accepted. Each chain below mixes two spellings of one left-associative operator without
\* parentheses: `\o`/`\circ`, `/\`/`\land`, `\/`/`\lor`, `\cup`/`\union`, `\cap`/`\intersect`. The
\* spellings name the same operator, so each chain associates to the left exactly as it would with
\* one spelling throughout, rather than being reported as a conflict between two operators of equal
\* precedence.

EXTENDS Sequences

CONSTANTS
    \* @type: Address;
    PID

(*--algorithm AcceptMixedSpellingOperatorChains {
    process (P = PID)
        variables
            \* @type: Seq(Int);
            s = <<1>> \o <<2>> \circ <<3>> \o <<4>>,
            \* @type: Bool;
            b = TRUE /\ TRUE \land FALSE /\ TRUE,
            \* @type: Bool;
            c = FALSE \/ FALSE \lor TRUE \/ FALSE,
            \* @type: Set(Int);
            u = {1} \cup {2} \union {3} \cup {4},
            \* @type: Set(Int);
            i = {1, 2, 3} \cap {2, 3} \intersect {3} \cap {3, 4};
    {
    p1: assert Len(s) = 4 /\ ~b /\ c /\ u = {1, 2, 3, 4} /\ i = {3};
        goto Done;
    }
}*)

====

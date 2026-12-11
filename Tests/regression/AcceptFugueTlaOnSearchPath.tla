---- MODULE AcceptFugueTlaOnSearchPath ----
\* Expect: accepted. The sidecar's `searchPath` puts the directory holding the shipped readable copy
\* `Fugue.tla` on `-I`, as a user would to run TLC on the same specification. `EXTENDS Fugue` still
\* means the builtin module, never that file: `Fugue` is resolved without any directory being
\* searched, so the file neither clashes with the builtin (no `ambiguousModule`) nor gets parsed.
\* The file itself does not type-check under this compiler (`MkSeq`'s body is a function where its
\* annotation says `Seq(a)`, error E0026), so reaching code generation also shows it was never read.

EXTENDS Fugue

CONSTANTS
    \* @type: Set(Address);
    Nodes

(*--algorithm AcceptFugueTlaOnSearchPath {
    process (node \in Nodes)
        variables
            \* @type: Address;
            peer = self;
    {
    p1: await (peer \prec self) \/ (self \succeq peer);
        peer := self;
        goto Done;
    }
}*)

====

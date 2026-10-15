(lang dune 3.0)
(name choreff)

(package
 (name choreff)
 (synopsis "Choreff: a choreographic programming language with effect handlers")
 (description
  "A ppxlib rewriter that adds choreographic typechecking and endpoint projection to OCaml 5, and the runtime library the projected code calls.")
 (depends
  (ocaml (>= 5.3))
  (dune (>= 3.0))
  (ppxlib (>= 0.38))
  (multicont (>= 1.0.3))))

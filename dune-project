(lang dune 3.0)
(name choreff)

(package
 (name choreff)
 (description "Choreff: A choreographic programming language with effect handlers")
 (depends 
  ocaml
  dune
  ppx_rewriter
  multicont)
 )

(using menhir 2.1)

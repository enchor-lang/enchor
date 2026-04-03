(lang dune 3.0)
(name choreff)

(package
 (name choreff)
 (description "Choreff: A choreographic programming language with effect handlers")
 (depends 
  ocaml
  dune
  multicont)
 )

(using menhir 2.1)

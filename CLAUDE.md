This project attempts to implement a choreographic programming language with effect handlers, Choreff. There are two parts to this project:

### "Compiler" for Choreff

A "compiler" for Choreff is implemented as a PPX rewriter that introduces choreographic typechecking and EPP in OCaml.

The files are located in src/ppx/*, which includes:
- choreo_ppx.ml: The PPX entry point.
- ast_of_ocaml.ml: Helpers for parsing OCaml ASTs.
- choreo_types.ml: Definitions and helpers for choreographic types.
- choreo_proj.ml: Helpers for endpoint projection (EPP).
- choreo_tc.ml: Includes main logic that performs typechecking and EPP.

Note. There is a deprecated transpiler from a custom source language (*.cf files) to OCaml. This involves all other files inside src/ directory.
Unless otherwise stated, ignore anything related to the deprecated transpiler.

Some example codes are given in examples/ directory; 
note that everything in the out/ subdirectories are for the deprecated transpiler.
Also note that the syntaxes are subject to change and may be inconsistent throughout examples. Some up-to-date examples include:
- examples/log/main.ml
- examples/stream/main.ml
- examples/state/main.ml
- examples/testppx/main.ml

Some information about the syntax of Choreff can be found at src/ppx/syntax.md.

### Formalization of Core Choreff (Ongoing)

The second part involves a Lean formalization of a core language for Choreff.
The is located in the formal/ directory.

The formalization is written as a Lyx file in lyx/choreo-par.lyx.
The concrete formalization is subject to change;
hence, when provided with contradicting details, treat the user-provided deatils as priority.
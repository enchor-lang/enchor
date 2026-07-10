This document describes the syntax of Choreff, implemented as a PPX library, in high level.

# Choreff Entry Point
To write choreographic code using Choreff, open the `choreff` block:
```
[%%choreff

...

]
```
This creates an extension node in OCaml ParseTree.
The code written inside this block will be typechecked and projected by Choreff.

## Top-level definitions

Choreff currently supports 3 types of top-level definitions:
1. Let bindings:
    ```
    let [@effects ...]? main_test (P, Q) : int [@at P] = 1 [@at P]
    ```
    This defines a top-level let binding. The first argument must be *process parameters*, i.e. the processes that are involved in this function. All process parameters must start with a capital.
    
    An optional `effects` attribute indicates the list of effects possibly raised by this function. More on this later.
    Calling this function follows a similar syntax: `main (A, B)`. Unlike regular OCaml, top-level definitions are always deferred,
    even if it has no other parameters.

2. ADTs:
    ```
    type[@procs P] chor_list =
    | Nil
    | Cons of (int [@at P]) * (chor_list [@procs P])
    ```
    The process parameters and arguments are both indicated using the `procs` attribute.
    Choreff supports recursive ADTs, but its correctness is not yet guaranteed.

3. Effect definitions:
    ```
    type _ Effect.t += Yield: (int [@at P]) -> (unit [@at P]) t [@procs (P)]
    ```
    The syntax is similar to plain OCaml, with extra process annotations.
    Note that unlike ADT definition, the `procs` attribute must come after the new constructor definition;
    this is because ADTs must have `procs` attached to the whole type definition,
    while effect definitions must have them attached to individual constructor definition.

TODO
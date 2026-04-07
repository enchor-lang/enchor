{
  description = "Choreff transpiler — research language to OCaml";

  inputs = {
    nixpkgs.url = "github:nixos/nixpkgs?ref=nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils, ... }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs { inherit system; };
        multicont = pkgs.ocamlPackages.buildDunePackage {
          pname = "multicont";
          version = "1.0.3";
          src = pkgs.fetchurl {
            url = "https://github.com/dhil/ocaml-multicont/releases/download/v1.0.3/multicont-1.0.3.tbz";
            hash = "sha256-Euqmj2gdZITrU8cvq+K4gGZENbH5TAn/DCtI6dAIQQM=";
          };
          buildInputs = [ pkgs.ocamlPackages.dune-configurator ];
        };
      in {
        devShells.default = pkgs.mkShell {
          buildInputs = with pkgs.ocamlPackages; [
            ocaml
            dune_3
            menhir
            ocaml-lsp
            ocamlformat
            utop
            multicont
            ppxlib
          ];
        };
      });
}

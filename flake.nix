{
  description = "Choreff: choreographic programming with effect handlers (OCaml ppx + Lean formalization)";

  inputs = {
    nixpkgs.url = "github:nixos/nixpkgs?ref=nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils, ... }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs { inherit system; };
        ppxlib = pkgs.ocamlPackages.ppxlib.overrideAttrs (_: rec {
          version = "0.38.0";
          src = pkgs.fetchurl {
            url = "https://github.com/ocaml-ppx/ppxlib/releases/download/${version}/ppxlib-${version}.tbz";
            hash = "sha256-ieBJsxAvZnCiE9NNgC6jqw/FMKiVnS8aHo24MAY0KaM=";
          };
        });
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
          buildInputs = (with pkgs.ocamlPackages; [
            ocaml
            dune_3
            ocaml-lsp
            ocamlformat
            utop
          ]) ++ [ 
            multicont 
            ppxlib 
            pkgs.elan 
            pkgs.uv 
            pkgs.python3
            pkgs.ripgrep
          ];
        };
      });
}

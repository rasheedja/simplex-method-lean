{
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-25.11";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs { inherit system; };
      in {
        devShells.default = pkgs.mkShell {
          buildInputs = [
            # elan reads `lean-toolchain` and provides the pinned `lean` and `lake`
            pkgs.elan
            pkgs.git
            pkgs.gh
            pkgs.jujutsu
          ];
        };
      });
}

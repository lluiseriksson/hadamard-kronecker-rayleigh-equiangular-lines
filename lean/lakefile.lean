import Lake
open Lake DSL

package «hadamard-rayleigh-equiangular» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib HadamardRayleigh where
  roots := #[`HadamardRayleigh]

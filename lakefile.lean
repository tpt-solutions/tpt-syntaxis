import Lake
open Lake DSL

package TPTSyntaxis {
  leanOptions := #[]
}

@[default_target]
lean_lib TPTSyntaxis {
  roots := #[`TPT]
  srcDir := "lean-src"
}

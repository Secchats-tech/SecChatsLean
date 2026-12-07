import Lake
open Lake DSL

package SecChatsLean where

@[default_target]
lean_lib SecChatsLean where

lean_exe oracle where
  root := `Main

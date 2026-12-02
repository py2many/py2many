set_option linter.unusedVariables false

def Uid :=
  { uid : Nat // 0 < uid ∧ uid < 1000 }

def Score :=
  { s : Nat // 0 ≤ s ∧ s ≤ 100 }

def SmallUid :=
  { x : Nat // x > 0 ∧ x < 1000 }

def get_uid (u : Uid) : Nat :=
  u.val

def make_uid : Uid :=
  ⟨42, by omega⟩

def score_to_uid (s : Score) : Uid :=
  ⟨(s.val + 1), by have h_dep0 := s.property; omega⟩

def show_small_uid (u : SmallUid) : Nat :=
  u.val

def main_func : IO Unit := do
  let u : Uid := ⟨42, by omega⟩
  let s : Score := ⟨85, by omega⟩
  IO.println (toString u.val)
  IO.println (toString s.val)
  IO.println (toString (get_uid ⟨42, by omega⟩))
  IO.println (toString (get_uid u))
  IO.println (toString (get_uid make_uid))
  let u2 : Uid := (score_to_uid s)
  IO.println (toString u2.val)
  IO.println (toString (show_small_uid ⟨99, by omega⟩))

def main : IO Unit := do
  main_func

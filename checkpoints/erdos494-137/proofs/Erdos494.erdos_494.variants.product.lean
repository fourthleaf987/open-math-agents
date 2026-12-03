import FormalConjectures.ErdosProblems.«494»

/-! The two witnesses are exchanged by division into 36. A triple and its complement
have product 36 cubed between them. The finite equality is checked over the naturals. -/

open Finset Erdos494

theorem OMA.solution : type_of% @Erdos494.erdos_494.variants.product := by
  let a : Finset ℕ := {1, 4, 6, 9, 12, 18}
  let b : Finset ℕ := {2, 3, 4, 6, 9, 36}
  let e : ℕ ↪ ℂ := ⟨Nat.cast, Nat.cast_injective⟩
  let products (s : Finset ℕ) := (s.powersetCard 3).val.map (fun u => u.prod id)
  have lift (s : Finset ℕ) : prodMultiset (s.map e) 3 = (products s).map e := by
    simp [prodMultiset, products, powersetCard_map, Multiset.map_map, e, Function.comp_def]
  refine ⟨a.map e, b.map e, by decide, by decide,
    ?_, ?_, ?_, ?_⟩
  · norm_num [a, e]
  · norm_num [b, e]
  · rw [lift, lift, show products a = products b by decide]
  · exact fun h => (by decide : a ≠ b) (map_injective e h)

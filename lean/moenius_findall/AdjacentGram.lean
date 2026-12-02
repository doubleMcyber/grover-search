import UpGram

/-! Complete adjacent occupancy coefficients, with every primitive label. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting

set_option backward.isDefEq.respectTransparency false in
theorem joined_adjacent_complete (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p q : ℕ) (hpq : p+q+1=4) (hp : p+1 ≤ Fintype.card α) (hq : q+1 ≤ Fintype.card β)
    (i : LevelLabels α (p+1)) (j : LevelLabels β q)
    (k : LevelLabels α p) (l : LevelLabels β (q+1)) :
    (∑ S : lev α (p+1), ∑ T : lev β q,
      (labelVector α (p+1) i S*labelVector β q j T)*
      (∑ U : lev α p, ∑ V : lev β (q+1),
        johnson (α ⊕ β) 4 (join4 (by omega) S T) (join4 (by omega) U V)*
          (labelVector α p k U*labelVector β (q+1) l V)))=
      (upEdge (Fintype.card α) p k.1.val*(if levelTag α (p+1) i=levelTag α p k then 1 else 0))*
      (upEdge (Fintype.card β) q j.1.val*(if levelTag β (q+1) l=levelTag β q j then 1 else 0)) := by
  classical
  calc
    _ = ((fun S => labelVector α (p+1) i S) ⬝ᵥ(up α p*ᵥ(fun U => labelVector α p k U)))*
        ((fun T => labelVector β q j T) ⬝ᵥ((up β q)ᵀ*ᵥ(fun V => labelVector β (q+1) l V))) :=
      joined_adjacent_bilinear α β p q hpq _ _ _ _
    _ = _ := by
      rw [transpose_dot (up β q) _ _,complete_up_gram α p hp,complete_up_gram β q hq]

end FiniteJohnson.Occupancy

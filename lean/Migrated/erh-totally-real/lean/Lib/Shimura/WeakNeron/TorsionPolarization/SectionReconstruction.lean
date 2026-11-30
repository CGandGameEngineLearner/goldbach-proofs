import Lib.Shimura.AbelianScheme.CubePerfAndSeesaw

/-! # Recovering a section from twisted generators on a cover -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace New.WeakNeron.TorsionPolarization.Reconstruction
open CubePerf

variable {Y : Scheme.{0}} {η J : Type} {M : LineBundle Y η}

abbrev coord (s : Sec M) (i : η) {U : Y.Opens} (hi : U ≤ M.opens i) : Γ(Y,U) :=
  rs Y hi (s.f i)

abbrev tr (M : LineBundle Y η) (i j : η) {U : Y.Opens} (hi : U ≤ M.opens i)
    (hj : U ≤ M.opens j) : Γ(Y,U) :=
  rs Y (le_inf hi hj) (transUnit M i j).val

theorem tr_mul (i j k : η) {U : Y.Opens} (hi : U ≤ M.opens i) (hj : U ≤ M.opens j)
    (hk : U ≤ M.opens k) : tr M i j hi hj * tr M j k hj hk = tr M i k hi hk := by
  refine eq_of_ofSection_eq fun A x hx ↦ ?_
  simp only [tr, map_mul, Pi.mul_apply, rs, PointFn.ofSection_map _ _ hx,
    ofSection_transUnit M i j (hx.mono (le_inf hi hj)),
    ofSection_transUnit M j k (hx.mono (le_inf hj hk)),
    ofSection_transUnit M i k (hx.mono (le_inf hi hk))]
  exact M.transition_trans i j k A x (hx.mono hi) (hx.mono hj) (hx.mono hk)

theorem tr_self (i : η) {U : Y.Opens} (hi : U ≤ M.opens i) : tr M i i hi hi = 1 := by
  refine eq_of_ofSection_eq fun A x hx ↦ ?_
  simp only [tr, rs, PointFn.ofSection_map _ _ hx,
    ofSection_transUnit M i i (hx.mono (le_inf hi hi)), M.transition_self i A x (hx.mono hi),
    PointFn.ofSection_eq hx, map_one]

theorem coord_congr (s : Sec M) (i j : η) {U : Y.Opens} (hi : U ≤ M.opens i)
    (hj : U ≤ M.opens j) : coord s i hi = tr M i j hi hj * coord s j hj := by
  simpa only [map_mul,rs_rs,coord,tr] using congrArg (rs Y (le_inf hi hj)) (s.compat i j)

variable (W : J → Y.Opens) (c : J → η) (hc : ∀ a, W a ≤ M.opens (c a))
    (hW : ⨆ a, W a = ⊤)

include hW

theorem eq_of_cover {U : Y.Opens} (x y : Γ(Y,U))
    (h : ∀ a, rs Y (inf_le_left : U ⊓ W a ≤ U) x = rs Y inf_le_left y) : x = y := by
  apply Y.sheaf.eq_of_locally_eq' (fun a ↦ U ⊓ W a) U (fun _ ↦ homOfLE inf_le_left) _ x y h
  simp [← inf_iSup_eq, hW]

theorem sec_ext {s t : Sec M} (h : ∀ a, coord s (c a) (hc a) = coord t (c a) (hc a)) : s = t := by
  suffices s.f = t.f by cases s; cases t; congr
  funext i
  apply eq_of_cover W hW
  intro a
  rw [show rs Y inf_le_left (s.f i) = _ from coord_congr s i (c a) inf_le_left
      (inf_le_right.trans (hc a)),
    show rs Y inf_le_left (t.f i) = _ from coord_congr t i (c a) inf_le_left
      (inf_le_right.trans (hc a))]
  congr 1
  exact (rs_rs (hc a) inf_le_right _).symm.trans <| (congrArg (rs Y inf_le_right) (h a)).trans
    (rs_rs (hc a) inf_le_right _)

theorem exists_section (t : ∀ a, Γ(Y,W a))
    (ht : ∀ a b (U : Y.Opens) (ha : U ≤ W a) (hb : U ≤ W b),
      rs Y ha (t a) = tr M (c a) (c b) (ha.trans (hc a)) (hb.trans (hc b)) * rs Y hb (t b)) :
    ∃ s : Sec M, ∀ a, coord s (c a) (hc a) = t a := by
  let v i a : Γ(Y,M.opens i ⊓ W a) :=
    tr M i (c a) inf_le_left (inf_le_right.trans (hc a)) * rs Y inf_le_right (t a)
  have glue i : ∃ s : Γ(Y,M.opens i), ∀ a, rs Y inf_le_left s = v i a := by
    obtain ⟨s,hs,-⟩ := Y.sheaf.existsUnique_gluing' (fun a ↦ M.opens i ⊓ W a) (M.opens i)
      (fun _ ↦ homOfLE inf_le_left) (by simp [← inf_iSup_eq,hW]) (v i) (by
        intro a b
        change rs Y inf_le_left (v i a) = rs Y inf_le_right (v i b)
        simp only [v,map_mul,tr,rs_rs]
        rw [ht a b _ (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right),
          ← mul_assoc]
        exact congrArg (· * _) (tr_mul i (c a) (c b) (inf_le_left.trans inf_le_left)
          ((inf_le_left.trans inf_le_right).trans (hc a)) ((inf_le_right.trans inf_le_right).trans (hc b))))
    exact ⟨s,hs⟩
  choose s hs using glue
  have hs' (i a) {U : Y.Opens} (hi : U ≤ M.opens i) (ha : U ≤ W a) :
      rs Y hi (s i) = tr M i (c a) hi (ha.trans (hc a)) * rs Y ha (t a) := by
    simpa only [v,map_mul,tr,rs_rs] using congrArg (rs Y (le_inf hi ha)) (hs i a)
  refine ⟨⟨s,fun i j ↦ eq_of_cover W hW _ _ fun a ↦ ?_⟩, fun a ↦ ?_⟩
  · simp only [map_mul,rs_rs]
    rw [hs' i a (inf_le_left.trans inf_le_left) inf_le_right,
      hs' j a (inf_le_left.trans inf_le_right) inf_le_right,← mul_assoc]
    exact congrArg (· * _) (tr_mul i j (c a) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) (inf_le_right.trans (hc a))).symm
  · change rs Y (hc a) (s (c a)) = t a
    rw [hs' (c a) a (hc a) le_rfl,tr_self,one_mul,rs_self]

end New.WeakNeron.TorsionPolarization.Reconstruction

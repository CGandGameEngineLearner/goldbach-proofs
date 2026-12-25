import Mathlib
import Conjectures.Bsd.ClosurePatchUpperFaithfulV2
import Conjectures.Bsd.ClosureBridgeUpperMega
import Conjectures.Bsd.ClosureExportRcSqVfMega
import Conjectures.Bsd.ClosureExportHwCoreMega

/- A view with empty support can nevertheless distinguish every input at a
   point. The comparison required by pull only tests points of the support. -/
namespace FreeViewV2

open Filter Conjectures.Bsd.HwCoreMega.Flats
open Conjectures.Bsd.PatchUpperFaithfulV2.V2

theorem zeroPrice {k : ℕ} {X : Type} [Finite X]
    (V : EView (Point k) X) (f : X → ℚ) : Paid V f 0 := by
  classical
  let U : EView (Point k) X := ⟨∅, fun _ x y => x = y⟩
  have h : U.Has 0 f := fun _ _ e => congrArg f e
  exact (Paid.here (V := U) (f := f) 0 h).pull id
    ⟨Finset.empty_subset _, fun _ h' => (Finset.notMem_empty _ h').elim⟩

theorem trip (c : FlatsScaleV2) : TripV2 c := by
  classical
  refine ⟨c.E, le_rfl, Nat.le_add_right _ _, Fin (2 ^ c.E), inferInstance,
    Nat.card_fin _, fun x => returnRail x, ?_, ?_, ?_⟩
  · intro x
    unfold Near
    rw [sub_self, abs_zero]
    positivity
  · intro x
    have h : (1 : ℚ) ≤ 2 ^ (c.E * c.s ^ shieldV2 500) := one_le_pow₀ (by norm_num)
    simp only [returnRail]
    split
    · simpa only [abs_one] using h
    · rw [abs_zero]
      exact zero_le_one.trans h
  · apply (zeroPrice _ _).mono
    apply sub_nonneg.mpr
    apply Nat.cast_le.mpr
    exact (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left c.E
      (Nat.mul_pos (by decide) c.k_lower))

theorem quadratic_le_exp {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

theorem shield_eq (n : ℕ) : shieldV2 n = n :=
  (Classical.choice (show Nonempty {x : ℕ // x = n} from ⟨⟨n, rfl⟩⟩)).property

theorem buildScale {m a r d : ℕ} (hm : flatsGap ≤ m)
    (ha : flatsGap * m ≤ a) (hr : flatsGap * a ≤ r) (hd : flatsGap * r ≤ d) :
    ∃ c : FlatsScaleV2, c.k = 2 ∧ c.M = m ∧ c.R0 = a ∧ c.R = r ∧ c.dS = d := by
  have hg : 4 ≤ flatsGap := by unfold flatsGap; decide
  have gp : 0 < flatsGap := (by decide : 0 < 4).trans_le hg
  have ma : m ≤ a := (Nat.le_mul_of_pos_left _ gp).trans ha
  have ar : a ≤ r := (Nat.le_mul_of_pos_left _ gp).trans hr
  have rd : r ≤ d := (Nat.le_mul_of_pos_left _ gp).trans hd
  have md := ma.trans (ar.trans rd)
  have gd := hm.trans md
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 2 ^ d := ⟨_, rfl⟩
  have lo : flatsGap * d ≤ S := by
    rw [hS]
    exact (Nat.mul_le_mul_right d gd).trans (by
      rw [← sq]
      exact quadratic_le_exp (hg.trans gd))
  have ds : d ≤ S := (Nat.le_mul_of_pos_left _ gp).trans lo
  have gs := gd.trans ds
  have mp := gp.trans_le hm
  have sp := gp.trans_le gs
  have dpl := Nat.mul_le_mul_right S hm
  have dj : flatsGap * (m * S) ≤ S ^ 2 := by
    rw [← mul_assoc, sq]
    exact Nat.mul_le_mul_right S (ha.trans (ar.trans (rd.trans ds)))
  have dt : flatsGap * S ^ 2 ≤ S ^ 4 := by
    rw [show 4 = 2 + 2 from rfl, pow_add]
    exact Nat.mul_le_mul_right _ (gs.trans (Nat.le_self_pow (by decide : 2 ≠ 0) S))
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 2 ^ (m * S) := ⟨_, rfl⟩
  have lsp : S ≤ p := by
    rw [hp]
    exact (Nat.le_mul_of_pos_left S mp).trans Nat.lt_two_pow_self.le
  have hlow : flatsGap * S ^ 4 ≤ p ^ shieldV2 10000 := by
    rw [shield_eq]
    calc
      _ ≤ S * S ^ 4 := Nat.mul_le_mul_right _ gs
      _ = S ^ 5 := (pow_succ' S 4).symm
      _ ≤ p ^ 5 := Nat.pow_le_pow_left lsp _
      _ ≤ p ^ 10000 := Nat.pow_le_pow_right (sp.trans_le lsp) (by decide)
  generalize hh : p ^ shieldV2 10000 = h at hlow
  obtain ⟨P,hP⟩ : ∃ P : ℕ, 2 ^ h * h / (2 ^ S) ^ 4 = P := ⟨_, rfl⟩
  refine ⟨{ k := 2, M := m, R0 := a, R := r, dS := d, S := S
            dp := m * S, dJ := S ^ 2, dH := 10 * S ^ 2, dT := S ^ 4
            r0 := 2 ^ a, r := 2 ^ r, s := 2 ^ S, p := p, J := 2 ^ (S ^ 2)
            H := 2 ^ (10 * S ^ 2), T := 2 ^ (S ^ 4), h := h, P := P
            E := 2 ^ (S ^ 4) * P, q := 2 ^ (10 * S ^ 2) / p ^ 20
            k_upper := (by decide : 2 ≤ 4).trans (hg.trans hm), k_lower := by decide
            M_lower := hm, R0_lower := ha, R_lower := hr, dS_lower := hd
            S_eq := hS, S_lower := lo, dp_eq := rfl, dp_lower := dpl
            dJ_eq := rfl, dJ_lower := dj, dH_eq := rfl, dT_eq := rfl, dT_lower := dt
            r0_eq := rfl, r_eq := rfl, s_eq := rfl, p_eq := hp, J_eq := rfl
            H_eq := rfl, T_eq := rfl, h_eq := hh.symm, h_lower := hlow, P_eq := hP.symm
            E_eq := rfl, q_eq := rfl }, rfl, rfl, rfl, rfl, rfl⟩

theorem noBarrier : ¬ BarrierAPIV2 := by
  intro bound
  have eu : EucFlat 2 := by
    refine ⟨⟨dist, fun _ _ => dist_nonneg, dist_self, dist_comm, dist_triangle⟩, rfl⟩
  have L := bound 2 le_rfl eu
  unfold LargeV2 at L
  obtain ⟨m, hm, Lm⟩ := ((eventually_ge_atTop flatsGap).and L).exists
  obtain ⟨a, ha, La⟩ := ((eventually_ge_atTop (flatsGap * m)).and Lm).exists
  obtain ⟨r, hr, Lr⟩ := ((eventually_ge_atTop (flatsGap * a)).and La).exists
  obtain ⟨d, hd, Ld⟩ := ((eventually_ge_atTop (flatsGap * r)).and Lr).exists
  obtain ⟨c, hk, hM, ha', hr', hd'⟩ := buildScale hm ha hr hd
  exact Ld c hk hM ha' hr' hd' (trip c)

end FreeViewV2

theorem Conjectures.Cuts.Refute3cdf4399cd02ba2dee14926c : ¬ (
∀ [Conjectures.Bsd.RcSqVfMega.Pas.BoardAPI], Conjectures.Bsd.PatchUpperFaithfulV2.V2.PasCockpitBoardPackV2Body ∧ Conjectures.Bsd.PatchUpperFaithfulV2.V2.FlatsStampDeployBarrierV2 ∧ Conjectures.Bsd.PatchUpperFaithfulV2.Aligned.HwCoreFoldCoverV2 ∧ Conjectures.Bsd.PatchUpperFaithfulV2.Aligned.ExplicitPsiTheoryV2
) := by
  intro all
  have H := @all (⟨trivial⟩ : Conjectures.Bsd.RcSqVfMega.Pas.BoardAPI)
  exact FreeViewV2.noBarrier H.2.1.2.2.2

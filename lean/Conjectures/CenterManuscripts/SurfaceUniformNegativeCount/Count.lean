import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Scale
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Witness
namespace Twig
noncomputable section

open SIO SGrid SurfaceCore SurfaceDigitLength

def param (m r : ℕ) (p : Tuple) := Tc m (power r) p.1 p.2.1 (p.2.2 0)
variable {G : Cfg} {Y : Aux G.data} {m r c H : ℕ} {W : ℕ → Prop}

def Indexed (G : Cfg) (Y : Aux G.data) (m r c H : ℕ) (p : Tuple) : Prop :=
  let T := param m r p
  Valid p ∧ BigC G.data Y c T ∧ Sep (size p ^ 6) (residue G T) ∧
    ∃ w ∈ ws (residue G T) (ceilingL c H) (size p ^ 6),
      Tag Y T p.1 w (p.2.2 1) (p.2.2 2) (p.2.2 3)

lemma count_indexed {S : Set Tuple} (hs : ∀ p ∈ S, Indexed G Y m r c H p) :
    S.Finite ∧ (S.ncard:ℝ) ≤ 600 * total * (c+2:ℝ)^2 * (1+Real.log H)^2 := by
  classical
  rw [mul_assoc (600 * total), ← mul_pow]
  apply sum_all (fun p hp => (hs p hp).1)
  intro s hsub n hn hn' hk
  by_cases hne : s.Nonempty
  · obtain ⟨p,hp⟩ := hne
    let T := param m r p
    have B := (hs p (hsub hp)).2.1
    have hsep : Sep (n^6) (residue G T) := by
      rw [← hn' p hp]; exact (hs p (hsub hp)).2.2.1
    have heq (q) (hq : q ∈ s) : p.1=q.1 ∧ p.2.1=q.2.1 ∧ p.2.2 0=q.2.2 0 :=
      same (hs p (hsub hp)).1 (hs q (hsub hq)).1 (hk p hp q hq)
    have hw : ∀ q ∈ s, ∃ w ∈ ws (residue G T) (ceilingL c H) (n^6),
        Tag Y T p.1 w (q.2.2 1) (q.2.2 2) (q.2.2 3) := by
      intro q hq
      obtain ⟨e1,e2,e3⟩ := heq q hq
      have et : T = param m r q := by unfold T param; rw [e1,e2,e3]
      rw [et,e1,← hn' q hq]
      exact (hs q (hsub hq)).2.2.2
    choose! f hf ht using hw
    have hi : Set.InjOn f (s:Set Tuple) := by
      intro u hu v hv huv
      obtain ⟨a,b,d⟩ := heq u hu
      obtain ⟨a',b',d'⟩ := heq v hv
      have hv' := ht v hv
      rw [← huv] at hv'
      obtain ⟨h1,h2,h3⟩ := tag_unique B (ht u hu) hv'
      exact Prod.ext (a.symm.trans a') (Prod.ext (b.symm.trans b') (by
        funext i
        fin_cases i
        · exact d.symm.trans d'
        · exact h1
        · exact h2
        · exact h3))
    obtain ⟨hf',hl⟩ := ws_count (one_le_pow₀ hn) hsep (ceilingL c H)
    have hb := Set.ncard_le_ncard_of_injOn f (fun q hq => hf q hq) hi hf'
    rw [Set.ncard_coe_finset] at hb
    rw [Nat.cast_pow] at hl
    exact (Nat.cast_le.mpr hb).trans hl
  rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
  positivity

lemma tc_ring {q : Qd} {t : ℂ} (ht : IsO q t) (m n e b : ℕ) : IsO q (Tc m n e b t) := by
  unfold Tc
  have h2 : IsO q 2 := by simpa using IsO.natCast (q := q) 2
  have h := (h2.add (IsO.natCast e)).add (IsO.natCast b)
  exact (IsO.natCast m).mul ((h.add ((h.pow _).mul (((h2.mul ht).add IsO.one).pow _))).pow _)

set_option maxHeartbeats 1300000 in
lemma to_index (hg : G.Ok W) {L : LiftHyp G.data} (hc : Compat G.data Y L)
    {C D : ℕ} (hlift : LiftOK L C r)
    (hsep : ∀ {q : Qd} {T : ℂ}, IsO q T → ∀ R : ℕ, 1 ≤ R → (D:ℝ)*R ≤ ‖T‖ → Sep R (residue G T))
    (hm : mult D C r ≤ m) (hm1 : 1 ≤ m)
    (hbig : ∀ T : ℂ, (m:ℝ) ≤ ‖T‖ → BigC G.data Y c T)
    (hH : 2 ≤ H) {p : Tuple} (hW : ¬W p.1)
    (hZ : evPC (pdOf Y).P (param m r p) p.1 (p.2.2 1) (p.2.2 2) (p.2.2 3) = 0)
    (hz : ‖p.2.2 3‖ ≤ H) {A : Subring ℂ} {q : Qd}
    (ha : ∀ z : ℂ, z ∈ A ↔ ∃ x y : ℤ, z = x+y*q.ω) (hv : ∀ i, p.2.2 i ∈ A) :
    Indexed G Y m r c H p := by
  let T := param m r p
  have ho (i) := memA_O ha (hv i)
  have ht : IsO q T := tc_ring (ho 0) _ _ _ _
  have hu := two_mul_add_one_ne ha (hv 0)
  obtain ⟨h1,-,h3⟩ := Tc_lower m (power r) hm1 (by unfold power;omega) p.1 p.2.1 (ho 0) hu
  have he : (p.1:ℝ) ≤ ‖T‖ := by
    change (2:ℝ)+p.1+p.2.1 ≤ ‖T‖ at h1
    linarith [Nat.cast_nonneg (α := ℝ) p.2.1]
  have hT : 2 ≤ ‖T‖ := by
    change (2:ℝ)+p.1+p.2.1 ≤ ‖T‖ at h1
    linarith [Nat.cast_nonneg (α := ℝ) p.2.1,Nat.cast_nonneg (α := ℝ) p.1]
  have B := hbig T h3
  have hgood := Cfg.good hg
  obtain ⟨w,hr,hw,hl,hb⟩ := word_info hgood Y L hc hlift ht B p.1 he _ _ _ (ho 1) (ho 2) (ho 3) hZ
  have hval := valid (p := p) (q := q) ((ha _).mp (hv 0))
  obtain ⟨hd,hh⟩ := large hval (ho 0) hu hm
  have hn : 1 ≤ size p := by unfold size; omega
  refine ⟨hval,B,hsep ht _ (one_le_pow₀ hn) hd,w,
    ⟨hr,?_,congruence hg ht B hw (ho 2),?_⟩,hw⟩
  · by_contra! hn'
    apply hW
    apply exact_W hgood p.1 w
    apply hl
    apply lt_of_le_of_lt _ hh
    gcongr
  · intro i
    apply log_bound hH hT
    exact (hb i).trans (mul_le_mul_of_nonneg_left
      (max_le (by exact_mod_cast (by omega : 1 ≤ H)) hz) (by positivity))

end
end Twig

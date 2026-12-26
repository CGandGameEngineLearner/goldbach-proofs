import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Avoid

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical

open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
variable {V : Type} [Field V] [CharZero V] [Algebra K V] [DecidableEq V]
variable {p : ℕ} [Fact p.Prime]

lemma extract {H : Type} [Field H] [NumberField H] (ι : H →+* V) (j : ℚ_[p] →+* V)
    {P : ℕ → Rows H → Prop}
    (h : ∀ᶠ n in u, ∃ A, InBox (IsIntegral ℤ) A ∧ P n A) :
    ∃ X : ℕ → Rows H, ∃ Y : Rows V, Tracks ι j X Y ∧ ∀ᶠ n in u, P n (X n) := by
  have hh (n) : ∃ A, InBox (IsIntegral ℤ) A ∧
      ((∃ B, InBox (IsIntegral ℤ) B ∧ P n B) → P n A) := by
    by_cases hm : ∃ B, InBox (IsIntegral ℤ) B ∧ P n B
    · obtain ⟨A,ha,hp⟩ := hm
      exact ⟨A,ha,fun _ => hp⟩
    exact ⟨0,fun _ _ => isIntegral_zero,fun a => (hm a).elim⟩
  choose X hx hk using hh
  choose Y hy using fun a b => lift_int ι j (f:=fun n => X n a b) (fun n => hx n a b)
  exact ⟨X,Y,hy,h.mono hk⟩

variable {H M : IntermediateField K (L K)} [NumberField M] [NumberField H] {q : ℕ}

lemma pass_local (ι : H →ₐ[K] V) (j : ℚ_[p] →+* V)
    (hq : 4 ≤ q) (d : SplitData E q M H) {c : Cand E H q}
    (h : ∀ᶠ n in u, trial E c n (IsIntegral ℤ)) :
    ∃ P : Pts E V, ∀ (τ : GalH K V) (σ : GalH K H), (∀ b, τ (ι b) = ι (σ b)) →
      (∀ a, τ (j a) = j a) → embed E ι (c σ).val = Action E τ P - P := by
  unfold trial at h
  obtain ⟨U,Y,hy,hu⟩ := extract ι.toRingHom j h
  have hf := pass_frame hy (W:=E.baseChange H) (hu.mono fun _ hn => hn.1)
  rw [map_base] at hf
  have ell : (E.baseChange V).IsElliptic :=
    ⟨by simpa [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ] using
        E.isUnit_Δ.map (algebraMap K V)⟩
  obtain ⟨i,hi⟩ := select_row _ hf
  let P := pt (E.baseChange V) (Y i)
  refine ⟨P,fun τ σ hτσ hj => ?_⟩
  have hs : Tracks ι.toRingHom j (fun n => move σ (U n)) (move τ Y) :=
    fun a b => (hy a b).natural τ.toAlgHom.toRingHom σ.toAlgHom.toRingHom hτσ hj
  obtain ⟨t,ht,ht'⟩ := avoid E ι hq d P (embed E ι (c σ).val)
  obtain ⟨Z,D,hd,hz⟩ := extract ι.toRingHom j (hu.mono fun _ hn => hn.2 σ t)
  have hg := pass_frame hd (W:=E.baseChange H) (hz.mono fun _ hn => hn.1)
  have hb := pass_bridge hy hd (W:=E.baseChange H) (w:=row t.val) (hz.mono fun _ hn => hn.2.1)
  have hb' := pass_bridge hd hs (W:=E.baseChange H) (w:=row ((c σ).val-t.val))
    (hz.mono fun _ hn => hn.2.2)
  rw [map_base] at hg hb hb'
  change Bridge exactP (E.baseChange V) Y (ι ∘ row t.val) D at hb
  change Bridge exactP (E.baseChange V) D (ι ∘ row ((c σ).val-t.val)) (move τ Y) at hb'
  rw [← row_embed] at hb
  rw [← row_embed,map_sub] at hb'
  obtain ⟨k,hk⟩ := select_row _ hg
  have a := cross_sum hi (ns _) hk ((bridge_iff _ _ _ _).mp hb i k) (by rw [rep];exact ht)
  rw [rep] at a
  obtain ⟨htau,he⟩ := move_pt E τ hi
  have b := cross_sum hk (ns _) htau ((bridge_iff _ _ _ _).mp hb' k i) (by rw [rep,a];exact ht')
  rw [rep,he,a] at b
  unfold P;rw [b];abel
end Witness
end
end PRank

import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildLarge

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Build

open Computable Polynomial

variable {K : Type} [Field K] [NumberField K] {a : K} {l : A}
    {w : Data} {u : Large} {m : ℕ} {T : Ops}

lemma base_realize {g x : A} (h : baseCheck T l g x = true) :
    ∃ F : Type, ∃ (_ : Field F) (_ : NumberField F) (b : F),
      valid b g ∧ val (val b x) l = 0 := by
  have hl := (T.legal_iff g).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp h).1).1
  obtain ⟨F,hF,nF,b,hb⟩ := RankPlane.realization g hl
  exact ⟨F,hF,nF,b,hb,(base_sound hb h).2⟩

lemma tower (ha : valid a l) (hs : baseCheck T l w.g w.a = true)
    (hl : baseCheck T w.g u.h u.x = true) :
    ∃ M H : IntermediateField K (L K), ∃ (_ : NumberField M) (_ : NumberField H) (μ : M) (β : H),
      M ≤ H ∧ valid μ w.g ∧ val μ w.a = algebraMap K M a ∧ valid β u.h ∧
      val β (subA u.x w.a) = algebraMap K H a ∧
      ∀ y, readH μ y = readH β (subA u.x y) := by
  obtain ⟨F,hF,nF,b,hb,hx⟩ := base_realize hs
  obtain ⟨J,hJ,nJ,c,hc,hy⟩ := base_realize hl
  let pb := RankPlane.genBasis b hb
  have he : aeval (val c u.x) (minpoly ℚ pb.gen) = 0 := by
    rw [show pb.gen = b by rfl,hb.1];exact hy
  let ψ := pb.lift _ he
  have hψ : ψ b = val c u.x := pb.lift_gen _ he
  have hmap (z : A) : ψ (val b z) = val c (subA u.x z) := by
    rw [val_subA,← hψ];exact val_compat ψ.toRingHom b z
  have hx' : val (val c (subA u.x w.a)) l = 0 := by
    rw [← hmap]
    exact (val_compat ψ.toRingHom _ l).symm.trans ((congrArg ψ hx).trans (map_zero ψ))
  obtain ⟨φ,hφ⟩ := chooseImage ha hx'
  obtain ⟨H,hH,β,hβ,haβ,heβ,hH'⟩ := image ha hc φ _ hφ
  obtain ⟨M,hM,μ,hμ,haμ,heμ,hM'⟩ := image ha hb (φ.comp ψ) w.a
    (by rw [AlgHom.comp_apply,hmap,hφ])
  refine ⟨M,H,hM,hH,μ,β,?_,hμ,haμ,hβ,haβ,?_⟩
  · intro y hy
    obtain ⟨z,rfl⟩ := (hM' _).mp hy
    exact (hH' _).mpr ⟨ψ z,rfl⟩
  intro y;rw [heμ,heβ,AlgHom.comp_apply,hmap]

def recode (x : A) (p : PtCode) := p.map fun t => (subA x t.1,subA x t.2)

def output (t : Data × Large) : Cert :=
  (t.2.h,subA t.2.x t.1.a,t.2.conj,t.1.ps.map (recode t.2.x))

lemma recodeC : Computable₂ recode := by
  have h : Computable (fun p : (A × PtCode) × (A × A) =>
      (subA p.1.1 p.2.1,subA p.1.1 p.2.2)) :=
    (subAC.comp (fst.comp fst) (fst.comp snd)).pair (subAC.comp (fst.comp fst) (snd.comp snd))
  exact (option_map snd h.to₂).to₂

lemma outputC : Computable output := by
  have h : Computable (fun t : Data × Large => t.2.h) := fst.comp (fst.comp snd)
  have x : Computable (fun t : Data × Large => t.2.x) := snd.comp (fst.comp snd)
  have v := h.pair ((subAC.comp x (snd.comp (fst.comp fst))).pair
    ((fst.comp (snd.comp snd)).pair (mapC (fst.comp (snd.comp (snd.comp (snd.comp fst))))
      (recodeC.comp (x.comp fst) snd).to₂)))
  refine v.of_eq ?_
  intro t; simp only [output,Large.h,Large.x,Large.conj,Data.a,Data.ps]

lemma sound {b c d e f : A} [(elliptic a b c d e f).IsElliptic] (ha : valid a l) (hm : 2 ≤ m)
    (hs : small T (l,b,c,d,e,f) m w = true) (hl : large T m w u = true) :
    Verified a (elliptic a b c d e f) m (output (w,u)) := by
  obtain ⟨M,H,hM,hH,μ,β,hMH,hμ,haμ,hβ,haβ,he⟩ :=
    tower ha (small_base hs) (large_base hl)
  obtain ⟨hn,hn',hi,hc,hroot⟩ := large_sound hβ hm hl
  obtain ⟨hd,ts,hts,htm,ht⟩ := small_sound hm hs hμ haμ hMH hroot
  refine ⟨M,H,hM,hH,β,hd,hn,hn',hi,hβ,haβ,hc,ts,hts,htm,?_⟩
  change (w.ps.map (recode u.x)).map (decodePt (readH β)) = _
  rw [← ht,List.map_map]
  apply List.map_congr_left
  intro p _
  cases p <;> simp [recode,decodePt,he]

end Build

end
end PRank

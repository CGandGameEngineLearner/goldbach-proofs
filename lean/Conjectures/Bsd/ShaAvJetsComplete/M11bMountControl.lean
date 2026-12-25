import Conjectures.Bsd.ShaAvJetsComplete.M11aMountPort

/-!
`coeff_{mul_control, control_mul, ofMatrix_one, mount_coeff}`, `shift_control`,
`mount_{local, robust, rank, plain}`, `short`, and `rank_gap` helpers on
`Conjectures.Bsd.ShaAvArenaV2.Op`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Jets/{Mount,Extras}.lean
  OAI/NumberTheory/ShaAV/SF/Jets/{Turn,Extras,Finish}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit hiding G
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.Pas Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical

namespace OpAlg

section ControlAndMount

variable {S A : Obj.{0}} {K G : Type} [Field K]

private lemma germEquiv_germ_m {α : Type} (j : Stage) (f : Sample → α) :
    germEquiv α (germ j f) = GermKit.g j f :=
  (germEquiv α).apply_symm_apply _

private lemma d_eq_heq_c {α β : Type} {a : α} {b : β}
    (h : (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩) : α = β ∧ HEq a b := by
  cases h; exact ⟨rfl, HEq.rfl⟩

private lemma same_stage_heq_c {j : Stage} {α₁ α₂ : Sample → Type}
    {v₁ : ∀ k, α₁ k} {v₂ : ∀ k, α₂ k} (h : pay j v₁ = pay j v₂) :
    ∀ᶠ k in base j, α₁ k = α₂ k ∧ HEq (v₁ k) (v₂ k) :=
  (geq.mp h).mono fun _ hk => d_eq_heq_c hk

private lemma hmat_apply_pay {M : HMatrix S S K} {i i' : S}
    {s : Stage} {α : Sample → Type} {mv : ∀ k, Matrix (α k) (α k) K}
    {iv jv : ∀ k, α k}
    (hS : S.token = GermKit.g s α) (hM : payload M = pay s mv)
    (hi : payload i = pay s iv) (hj : payload i' = pay s jv) :
    M i i' = germ s (fun k => mv k (iv k) (jv k)) := by
  change (germEquiv K).symm _ = _
  apply (germEquiv K).injective
  rw [Equiv.apply_symm_apply, germEquiv_germ_m]
  let pt := obj_pair_tok S S
  let s0 := pt.choose; let α0 := pt.choose_spec.choose; let β0 := pt.choose_spec.choose_spec.choose
  have hS0 : S.token = GermKit.g s0 α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hS0' : S.token = GermKit.g s0 β0 := pt.choose_spec.choose_spec.choose_spec.2
  have hM0 : (HMatrix S S K).token = GermKit.g s0 (fun k => Matrix (α0 k) (β0 k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken]
    conv_lhs => arg 2; rw [hS0]
    conv_lhs => arg 3; rw [hS0']
    rfl
  let pm := exists_pay ((tok_payload M).trans hM0)
  let rm := pm.choose; let m0 := pm.choose_spec.choose
  let pi := exists_pay ((tok_payload i).trans (hS0.trans (g_reidx rm α0).symm))
  let ri := pi.choose; let i0 := pi.choose_spec.choose
  let pj := exists_pay ((tok_payload i').trans (hS0'.trans (g_reidx (rm.comp ri) β0).symm))
  let rj := pj.choose; let j0 := pj.choose_spec.choose
  let w := rj.stage.joint s
  let q0 := Reidx.grow (Stage.le_joint_left rj.stage s)
  let q1 := Reidx.grow (Stage.le_joint_right rj.stage s)
  change GermKit.g rj.stage (fun k => m0 (ri (rj k)) (i0 (rj k)) (j0 k)) = _
  rw [← g_reidx q0, ← g_reidx q1]
  have eS : ∀ᶠ k in base w, α0 (rm (ri (rj (q0 k)))) = α (q1 k) :=
    geq.mp ((g_reidx q0 _).trans ((g_reidx (rm.comp (ri.comp rj)) α0).trans
      (hS0.symm.trans (hS.trans (g_reidx q1 α).symm))))
  have eS' : ∀ᶠ k in base w, β0 (rm (ri (rj (q0 k)))) = α (q1 k) :=
    geq.mp ((g_reidx q0 _).trans ((g_reidx (rm.comp (ri.comp rj)) β0).trans
      (hS0'.symm.trans (hS.trans (g_reidx q1 α).symm))))
  have em : ∀ᶠ k in base w, HEq (m0 (ri (rj (q0 k)))) (mv (q1 k)) :=
    (same_stage_heq_c ((pay_reidx q0 _).trans ((pay_reidx rj _).trans ((pay_reidx ri _).trans
      (pm.choose_spec.choose_spec.trans (hM.trans (pay_reidx q1 mv).symm)))))).mono fun _ h => h.2
  have ei : ∀ᶠ k in base w, HEq (i0 (rj (q0 k))) (iv (q1 k)) :=
    (same_stage_heq_c ((pay_reidx q0 _).trans ((pay_reidx rj _).trans
      (pi.choose_spec.choose_spec.trans (hi.trans (pay_reidx q1 iv).symm))))).mono fun _ h => h.2
  have ej : ∀ᶠ k in base w, HEq (j0 (q0 k)) (jv (q1 k)) :=
    (same_stage_heq_c ((pay_reidx q0 _).trans
      (pj.choose_spec.choose_spec.trans (hj.trans (pay_reidx q1 jv).symm)))).mono fun _ h => h.2
  exact geq.mpr ((eS.and (eS'.and (em.and (ei.and ej)))).mono fun k ⟨es, es', hm, hi', hj'⟩ => by
    have : ∀ {X₁ X₂ Y : Type} (e1 : X₁ = Y) (e2 : X₂ = Y)
        {m₁ : Matrix X₁ X₂ K} {m₂ : Matrix Y Y K}
        {a₁ : X₁} {b₁ : X₂} {a₂ b₂ : Y}, HEq m₁ m₂ → HEq a₁ a₂ → HEq b₁ b₂ →
        m₁ a₁ b₁ = m₂ a₂ b₂ := by
      intro X₁ X₂ Y e1 e2 m₁ m₂ a₁ b₁ a₂ b₂ hm ha hb
      subst e1; subst e2; cases eq_of_heq hm; cases eq_of_heq ha; cases eq_of_heq hb; rfl
    exact this es es' hm hi' hj')

lemma coeff_mul_control [HIdx S] [Group G] (M : Op S K G) (fn : Arr S (fixed G))
    (i i' : S) (g₀ : Hy G) :
    Op.coeff (M * Op.control fn) i i' g₀ =
      Op.coeff M i i' (g₀ * (fn i')⁻¹) := by
  obtain ⟨j0, α0, f0, d0, mv0, hS0, hf0, hd0, hM0⟩ := op_repr1 M
  have hF0 : (Arr S (fixed G)).token = GermKit.g j0 (fun k => α0 k → G) := by
    rw [Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨rf, fv0, hfv0⟩ := exists_pay ((tok_payload fn).trans hF0)
  obtain ⟨ri, iv0, hiv0⟩ := exists_pay ((tok_payload i).trans (hS0.trans (g_reidx rf α0).symm))
  obtain ⟨rj, jv0, hjv0⟩ :=
    exists_pay ((tok_payload i').trans (hS0.trans (g_reidx (rf.comp ri) α0).symm))
  obtain ⟨sg, gv0, hgv0⟩ := g_surj G (germEquiv G g₀)
  let j := rj.stage.joint sg
  let r1 := Reidx.grow (Stage.le_joint_left rj.stage sg)
  let r2 := Reidx.grow (Stage.le_joint_right rj.stage sg)
  let α : Sample → Type := fun k => α0 (rf (ri (rj (r1 k))))
  let fS : ∀ k, Fintype (α k) := fun k => f0 (rf (ri (rj (r1 k))))
  let dS : ∀ k, DecidableEq (α k) := fun k => d0 (rf (ri (rj (r1 k))))
  let mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G) := fun k => mv0 (rf (ri (rj (r1 k))))
  let fv : ∀ k, α k → G := fun k => fv0 (ri (rj (r1 k)))
  let iv : ∀ k, α k := fun k => iv0 (rj (r1 k))
  let jv : ∀ k, α k := fun k => jv0 (r1 k)
  let gv : Sample → G := fun k => gv0 (r2 k)
  have hSt : S.token = GermKit.g j α := hS0.trans (g_reidx (((rf.comp ri).comp rj).comp r1) α0).symm
  have hfS : payload (inferInstance : HIdx S).idxFin = pay j fS :=
    hf0.trans (pay_reidx (((rf.comp ri).comp rj).comp r1) f0).symm
  have hdS : payload (inferInstance : HIdx S).idxDec = pay j dS :=
    hd0.trans (pay_reidx (((rf.comp ri).comp rj).comp r1) d0).symm
  have hM : payload M = pay j mv := hM0.trans (pay_reidx (((rf.comp ri).comp rj).comp r1) mv0).symm
  have hF : payload fn = pay j fv := hfv0.symm.trans (pay_reidx ((ri.comp rj).comp r1) fv0).symm
  have hi : payload i = pay j iv := hiv0.symm.trans (pay_reidx (rj.comp r1) iv0).symm
  have hj : payload i' = pay j jv := hjv0.symm.trans (pay_reidx r1 jv0).symm
  have hg : germEquiv G g₀ = GermKit.g j gv := hgv0.symm.trans (g_reidx r2 gv0).symm
  have hfn_eq : fn i' = germ j (fun k => fv k (jv k)) := by
    have hp := ieval_pay hSt (show (fixed G).token = GermKit.g j (fun _ => G) from rfl) hF hj
    have hpayC : payload (fn i') = payC G (germEquiv G (fn i')) := rfl
    have heq : payC G (germEquiv G (fn i')) = payC G (GermKit.g j (fun k => fv k (jv k))) := by
      rw [← hpayC, hp]; rfl
    exact (germEquiv G).injective (((payCEquiv G).injective (Subtype.ext heq)).trans (germEquiv_germ_m ..).symm)
  have hg_inv : germEquiv G (g₀ * (fn i')⁻¹) = GermKit.g j (fun k => gv k * (fv k (jv k))⁻¹) := by
    have hg0 : g₀ = germ j gv := (germEquiv G).injective (hg.trans (germEquiv_germ_m j gv).symm)
    rw [hg0, hfn_eq, show (germ j (fun k => fv k (jv k)))⁻¹ =
      germ j (fun k => (fv k (jv k))⁻¹) from hyMap_germ Inv.inv j _, germ_mul, germEquiv_germ_m]
  rw [coeff_eq_pay hSt (OpExt.mul_pay hSt hfS hdS hM (OpExt.control_pay hSt hdS hF)) hi hj hg,
      coeff_eq_pay hSt hM hi hj hg_inv]
  refine germ_eq_iff.mpr (Eventually.of_forall fun k => ?_)
  letI := fS k; letI := dS k
  rw [Matrix.mul_diagonal, MonoidAlgebra.coeff_mul]
  rw [Finsupp.sum, Finset.sum_eq_single (gv k * (fv k (jv k))⁻¹)]
  · rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp [mul_assoc]
  · intro a _ hne
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    have hne' : a * fv k (jv k) ≠ gv k := fun h => hne (eq_mul_inv_of_mul_eq h)
    simp [hne']
  · intro hnot
    have ha0 : (mv k (iv k) (jv k)).coeff (gv k * (fv k (jv k))⁻¹) = 0 := by
      by_contra hnz
      exact hnot (Finsupp.mem_support_iff.mpr hnz)
    simp [ha0]

lemma coeff_control_mul [HIdx S] [Group G] (fn : Arr S (fixed G)) (M : Op S K G)
    (i i' : S) (g₀ : Hy G) :
    Op.coeff (Op.control fn * M) i i' g₀ =
      Op.coeff M i i' ((fn i)⁻¹ * g₀) := by
  obtain ⟨j0, α0, f0, d0, mv0, hS0, hf0, hd0, hM0⟩ := op_repr1 M
  have hF0 : (Arr S (fixed G)).token = GermKit.g j0 (fun k => α0 k → G) := by
    rw [Arr, obj₂, Obj.token_ofToken, hS0]; rfl
  obtain ⟨rf, fv0, hfv0⟩ := exists_pay ((tok_payload fn).trans hF0)
  obtain ⟨ri, iv0, hiv0⟩ := exists_pay ((tok_payload i).trans (hS0.trans (g_reidx rf α0).symm))
  obtain ⟨rj, jv0, hjv0⟩ :=
    exists_pay ((tok_payload i').trans (hS0.trans (g_reidx (rf.comp ri) α0).symm))
  obtain ⟨sg, gv0, hgv0⟩ := g_surj G (germEquiv G g₀)
  let j := rj.stage.joint sg
  let r1 := Reidx.grow (Stage.le_joint_left rj.stage sg)
  let r2 := Reidx.grow (Stage.le_joint_right rj.stage sg)
  let α : Sample → Type := fun k => α0 (rf (ri (rj (r1 k))))
  let fS : ∀ k, Fintype (α k) := fun k => f0 (rf (ri (rj (r1 k))))
  let dS : ∀ k, DecidableEq (α k) := fun k => d0 (rf (ri (rj (r1 k))))
  let mv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G) := fun k => mv0 (rf (ri (rj (r1 k))))
  let fv : ∀ k, α k → G := fun k => fv0 (ri (rj (r1 k)))
  let iv : ∀ k, α k := fun k => iv0 (rj (r1 k))
  let jv : ∀ k, α k := fun k => jv0 (r1 k)
  let gv : Sample → G := fun k => gv0 (r2 k)
  have hSt : S.token = GermKit.g j α := hS0.trans (g_reidx (((rf.comp ri).comp rj).comp r1) α0).symm
  have hfS : payload (inferInstance : HIdx S).idxFin = pay j fS :=
    hf0.trans (pay_reidx (((rf.comp ri).comp rj).comp r1) f0).symm
  have hdS : payload (inferInstance : HIdx S).idxDec = pay j dS :=
    hd0.trans (pay_reidx (((rf.comp ri).comp rj).comp r1) d0).symm
  have hM : payload M = pay j mv := hM0.trans (pay_reidx (((rf.comp ri).comp rj).comp r1) mv0).symm
  have hF : payload fn = pay j fv := hfv0.symm.trans (pay_reidx ((ri.comp rj).comp r1) fv0).symm
  have hi : payload i = pay j iv := hiv0.symm.trans (pay_reidx (rj.comp r1) iv0).symm
  have hj : payload i' = pay j jv := hjv0.symm.trans (pay_reidx r1 jv0).symm
  have hg : germEquiv G g₀ = GermKit.g j gv := hgv0.symm.trans (g_reidx r2 gv0).symm
  have hfn_eq : fn i = germ j (fun k => fv k (iv k)) := by
    have hp := ieval_pay hSt (show (fixed G).token = GermKit.g j (fun _ => G) from rfl) hF hi
    have hpayC : payload (fn i) = payC G (germEquiv G (fn i)) := rfl
    have heq : payC G (germEquiv G (fn i)) = payC G (GermKit.g j (fun k => fv k (iv k))) := by
      rw [← hpayC, hp]; rfl
    exact (germEquiv G).injective (((payCEquiv G).injective (Subtype.ext heq)).trans (germEquiv_germ_m ..).symm)
  have hg_inv : germEquiv G ((fn i)⁻¹ * g₀) = GermKit.g j (fun k => (fv k (iv k))⁻¹ * gv k) := by
    have hg0 : g₀ = germ j gv := (germEquiv G).injective (hg.trans (germEquiv_germ_m j gv).symm)
    rw [hg0, hfn_eq, show (germ j (fun k => fv k (iv k)))⁻¹ =
      germ j (fun k => (fv k (iv k))⁻¹) from hyMap_germ Inv.inv j _, germ_mul, germEquiv_germ_m]
  rw [coeff_eq_pay hSt (OpExt.mul_pay hSt hfS hdS (OpExt.control_pay hSt hdS hF) hM) hi hj hg,
      coeff_eq_pay hSt hM hi hj hg_inv]
  refine germ_eq_iff.mpr (Eventually.of_forall fun k => ?_)
  letI := fS k; letI := dS k
  rw [Matrix.diagonal_mul, MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum, Finset.sum_eq_single ((fv k (iv k))⁻¹ * gv k)]
  · simp [mul_assoc]
  · intro b _ hne
    have hne' : fv k (iv k) * b ≠ gv k := fun h => hne (eq_inv_mul_of_mul_eq h)
    simp [hne']
  · intro hnot
    have hb0 : (mv k (iv k) (jv k)).coeff ((fv k (iv k))⁻¹ * gv k) = 0 := by
      by_contra hnz
      exact hnot (Finsupp.mem_support_iff.mpr hnz)
    simp [hb0]

end ControlAndMount

end OpAlg

namespace JetsExt

section MountLemmas

variable {S A : Obj.{0}} {K : Type} [Field K] [HIdx S] [HIdx A]

lemma mount_coeff {p : HP S A} {X : HMatrix A A K} {i i' : S} {g₀ : Hy Gate}
    (h : Op.coeff (mount p X) i i' g₀ ≠ 0) :
    Op.coeff (mount p X) i i' g₀ = X (p i) (p i') := by
  have hg1 : g₀ = 1 := by
    by_contra hne
    rw [mount_apply, OpAlg.inflate_ofMatrix] at h
    exact h (OpAlg.coeff_ofMatrix_ne_one _ i i' hne)
  subst hg1
  let s0 := (support S.token).joint (support A.token)
  obtain ⟨α0, hS0⟩ := support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)
  obtain ⟨β0, hA0⟩ := support_le (d := A.token) (j := s0) (Stage.le_joint_right ..)
  have hP0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, Obj.token_ofToken, ← hS0, ← hA0]; rfl
  have hX0 : (HMatrix A A K).token = GermKit.g s0 (fun k => Matrix (β0 k) (β0 k) K) := by
    rw [HMatrix, obj₂, Obj.token_ofToken, ← hA0]; rfl
  obtain ⟨rp, pv, hpv⟩ := exists_pay ((tok_payload p).trans hP0)
  obtain ⟨rx, xv, hxv⟩ := exists_pay ((tok_payload X).trans (hX0.trans (g_reidx rp _).symm))
  obtain ⟨ri, iv, hiv⟩ :=
    exists_pay ((tok_payload i).trans (hS0.symm.trans (g_reidx (rp.comp rx) _).symm))
  obtain ⟨rj, jv, hjv⟩ :=
    exists_pay ((tok_payload i').trans (hS0.symm.trans (g_reidx ((rp.comp rx).comp ri) _).symm))
  let j := rj.stage
  let α : Sample → Type := fun k => α0 (rp (rx (ri (rj k))))
  let β : Sample → Type := fun k => β0 (rp (rx (ri (rj k))))
  let pv' : ∀ k, Port (α k) (β k) := fun k => pv (rx (ri (rj k)))
  let xv' : ∀ k, Matrix (β k) (β k) K := fun k => xv (ri (rj k))
  let iv' : ∀ k, α k := fun k => iv (rj k)
  let jv' : ∀ k, α k := fun k => jv k
  have hSt : S.token = GermKit.g j α :=
    hS0.symm.trans (g_reidx (((rp.comp rx).comp ri).comp rj) α0).symm
  have hAt : A.token = GermKit.g j β :=
    hA0.symm.trans (g_reidx (((rp.comp rx).comp ri).comp rj) β0).symm
  have hP : payload p = pay j pv' := hpv.symm.trans (pay_reidx ((rx.comp ri).comp rj) pv).symm
  have hX : payload X = pay j xv' := hxv.symm.trans (pay_reidx (ri.comp rj) xv).symm
  have hi : payload i = pay j iv' := hiv.symm.trans (pay_reidx rj iv).symm
  have hj : payload i' = pay j jv' := hjv.symm
  have h1 : germEquiv Gate (1 : Hy Gate) = GermKit.g j (fun _ => (1 : Gate)) := by
    rw [show (1 : Hy Gate) = germ j (fun _ => (1 : Gate)) from (germ_const j 1).symm]
    exact (germEquiv Gate).apply_symm_apply _
  have hmc := OpAlg.coeff_eq_pay hSt
    (OpExt.inflate_pay hSt hAt hP (OpExt.ofMatrix_pay hAt hX)) hi hj h1
  have hfib : ∀ᶠ k in base j, (pv' k).Fiber (iv' k) (jv' k) := by
    by_contra hnot
    apply h
    have hnf : ∀ᶠ k in base j, ¬ (pv' k).Fiber (iv' k) (jv' k) :=
      ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
        (Eventually.of_forall fun k => Classical.em _)).resolve_left hnot
    rw [mount_apply, hmc, show (0 : Hy K) = germ j (fun _ => (0 : K)) from (germ_const j 0).symm]
    exact germ_eq_iff.mpr (hnf.mono fun k hk => by simp [Port.infM, Port.vary, hk])
  have hpi := OpAlg.hp_apply_pay hSt hAt hP hi
  have hpj := OpAlg.hp_apply_pay hSt hAt hP hj
  rw [mount_apply, hmc, OpAlg.hmat_apply_pay hAt hX hpi hpj]
  exact germ_eq_iff.mpr (hfib.mono fun k hk => by
    simp [Port.infM, Port.vary, hk, MonoidAlgebra.coeff_single])

lemma mount_local [Nonempty S] {p : HP S A} {X : HMatrix A A K} {q : Nat.Primes}
    {v : FinEmb K q} [NumberField K]
    (h : ∃ (j : Stage) (α : Sample → Type) (xv : ∀ k, Matrix (α k) (α k) K),
      A.token = GermKit.g j α ∧ payload X = pay j xv ∧
      letI : Fact q.val.Prime := ⟨q.property⟩
      ∀ᶠ k in base j, ∀ i i', ‖v (xv k i i')‖ ≤ 1) :
    Op.Local v (mount p X) := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  refine ⟨OpAlg.finiteSupport_of_pure (mount_pure p X), ?_⟩
  obtain ⟨j0, α0, xv0, hA0, hX0, hv0⟩ := h
  let s0 := (support S.token).joint j0
  obtain ⟨γ0, hS0⟩ := support_le (d := S.token) (j := s0) (Stage.le_joint_left ..)
  let r0 := Reidx.grow (Stage.le_joint_right (support S.token) j0)
  have hS1 : S.token = GermKit.g s0 γ0 := hS0.symm
  have hA1 : A.token = GermKit.g s0 (fun k => α0 (r0 k)) := hA0.trans (g_reidx r0 α0).symm
  have hP1 : (HP S A).token = GermKit.g s0 (fun k => Port (γ0 k) (α0 (r0 k))) := by
    rw [HP, obj₂, Obj.token_ofToken, hS1, hA1]; rfl
  obtain ⟨rp, pv, hpv⟩ := exists_pay ((tok_payload p).trans hP1)
  let j := rp.stage
  have hSt : S.token = GermKit.g j (fun k => γ0 (rp k)) := hS1.trans (g_reidx rp γ0).symm
  have hAt : A.token = GermKit.g j (fun k => α0 (r0 (rp k))) := hA1.trans (g_reidx rp _).symm
  have hP : payload p = pay j pv := hpv.symm
  have hX : payload X = pay j (fun k => xv0 (r0 (rp k))) :=
    hX0.trans (pay_reidx (r0.comp rp) xv0).symm
  refine (OpExt.integralAt_iff_pay v hSt
    (OpExt.inflate_pay hSt hAt hP (OpExt.ofMatrix_pay hAt hX))).mpr ?_
  refine ((eventually_reidx_iff (r0.comp rp) _).mpr hv0).mono fun k hk i i' g₀ => ?_
  simp only [Port.infM, Port.vary, Matrix.of_apply, Matrix.map_apply]
  split_ifs
  · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> [exact hk ..; simp]
  · simp

lemma mount_rank [Nonempty S] [Nonempty A] {p : HP S A} {X : HMatrix A A K} {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ∃ (j : Stage) (α : Sample → Type) (fA : ∀ k, Fintype (α k))
        (xv : ∀ k, Matrix (α k) (α k) K),
      A.token = GermKit.g j α ∧ payload (inferInstance : HIdx A).idxFin = pay j fA ∧
      payload X = pay j xv ∧
      ∀ᶠ k in base j, letI := fA k; ((xv k).rank : ℝ) ≤ ε * Fintype.card (α k)) :
    Op.rank (mount p X) ≤ ε := by
  rw [mount_apply, OpAlg.rank_inflate]
  obtain ⟨j, α, fA, xv, hAt, hfA, hX, hle⟩ := h
  have hraw : (Op.ofMatrix (G := Gate) X).rawRank =
      germ j (fun k => letI := fA k; (xv k).rank) := by
    rw [OpExt.rawRank_eq_pay hAt hfA (OpExt.ofMatrix_pay hAt hX)]
    refine germ_eq_iff.mpr (Eventually.of_forall fun k => ?_)
    letI := fA k
    congr 1; ext i i'; simp [MonoidAlgebra.coeff_single]
  have hcardA : hcard A = germ j (fun k => letI := fA k; Fintype.card (α k)) := by
    unfold hcard; rw [hAt]
    change germ j (fun k => Nat.card (α k)) = _
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => by
      letI := fA k; exact Nat.card_eq_fintype_card)
  refine (HasSt.le (OpAlg.rank_hasSt _) (HasSt.of_std ε)).mpr (by
    intro ⟨m, hm⟩
    have hle' : hnatToReal (Op.ofMatrix (G := Gate) X).rawRank / hnatToReal (hcard A) ≤ std ε := by
      rw [hraw, hcardA, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ, germ_div,
        show std ε = germ j (fun _ => ε) from (germ_const j ε).symm]
      refine germ_le_iff.mpr (hle.mono fun k hk => ?_)
      letI := fA k
      by_cases hz : Fintype.card (α k) = 0
      · simp [hz, hε]
      · exact (div_le_iff₀ (by positivity)).mpr hk
    rw [max_eq_right (sub_nonpos.mpr hle'), abs_zero, mul_zero, abs_one] at hm
    norm_num at hm)

lemma mount_plain {K : Amb} [NumberField K] {n : Hy ℕ} [Fits S n] [Nonempty S]
    {p : HP S A} {X : HMatrix A A K} {a : Hy ℝ}
    (h : HTag X a) (hu : IsUnit X) (ha : Grow 2 a (hnatToReal n)) :
    Plain n p (mount p X) :=
  ⟨mount_on p X, mount_pure p X, hTag_rat h ha p, mount_unit p hu⟩

lemma mount_robust [NumberField K] [Nonempty S] {p : HP S A} {X : HMatrix A A K}
    {q : Nat.Primes} {v : FinEmb K q}
    (h : ∃ (j : Stage) (α : Sample → Type) (fA : ∀ k, Fintype (α k)) (dA : ∀ k, DecidableEq (α k))
        (xv : ∀ k, Matrix (α k) (α k) K),
      A.token = GermKit.g j α ∧ payload (inferInstance : HIdx A).idxFin = pay j fA ∧
      payload (inferInstance : HIdx A).idxDec = pay j dA ∧
      payload X = pay j xv ∧
      letI : Fact q.val.Prime := ⟨q.property⟩
      ∀ᶠ k in base j, letI := fA k; letI := dA k;
        IsUnit (xv k) ∧
        (∀ i i', ‖v (xv k i i')‖ ≤ 1) ∧ (∀ i i', ‖v ((Ring.inverse (xv k)) i i')‖ ≤ 1)) :
    Robust v (mount p X) := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨j, α, fA, dA, xv, hAt, hfA, hdA, hX, hloc⟩ := h
  let yv : ∀ k, Matrix (α k) (α k) K := fun k => letI := fA k; letI := dA k; Ring.inverse (xv k)
  let Y : HMatrix A A K :=
    fromPayload _ (pay j yv)
      ((tok_pay ..).trans (by rw [HMatrix, obj₂, Obj.token_ofToken, hAt]; rfl))
  have hY : payload Y = pay j yv := payload_fromPayload _ _
  have hXY : Op.ofMatrix (G := Gate) X * Op.ofMatrix (G := Gate) Y = 1 := by
    refine OpAlg.op_eq_of_pay
      (OpExt.mul_pay hAt hfA hdA (OpExt.ofMatrix_pay hAt hX) (OpExt.ofMatrix_pay hAt hY))
      (OpExt.one_pay hAt hdA) ?_
    refine hloc.mono fun k hk => ?_
    letI := fA k; letI := dA k
    have hmul : (xv k).map (MonoidAlgebra.single (1 : Gate)) *
        (yv k).map (MonoidAlgebra.single (1 : Gate)) =
        (xv k * yv k).map (MonoidAlgebra.single (1 : Gate)) := by
      ext i i' : 2
      refine Finsupp.ext fun g₀ => ?_
      have hcsum : ∀ (t : Finset (α k)) (f : α k → MonoidAlgebra K Gate),
          (∑ l ∈ t, f l).coeff g₀ = ∑ l ∈ t, (f l).coeff g₀ := fun t f => by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih, MonoidAlgebra.coeff_add]
      change (∑ l, MonoidAlgebra.single (1 : Gate) (xv k i l) *
          MonoidAlgebra.single (1 : Gate) (yv k l i')).coeff g₀ =
        (MonoidAlgebra.single (1 : Gate) (∑ l, xv k i l * yv k l i')).coeff g₀
      rw [hcsum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hg : g₀ = 1
      · subst hg; simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
      · simp [Ne.symm hg, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
    rw [hmul, Ring.mul_inverse_cancel _ hk.1]
    ext i i'; simp [Matrix.one_apply, MonoidAlgebra.one_def]
    split_ifs <;> simp
  have hYX : Op.ofMatrix (G := Gate) Y * Op.ofMatrix (G := Gate) X = 1 := by
    refine OpAlg.op_eq_of_pay
      (OpExt.mul_pay hAt hfA hdA (OpExt.ofMatrix_pay hAt hY) (OpExt.ofMatrix_pay hAt hX))
      (OpExt.one_pay hAt hdA) ?_
    refine hloc.mono fun k hk => ?_
    letI := fA k; letI := dA k
    have hmul : (yv k).map (MonoidAlgebra.single (1 : Gate)) *
        (xv k).map (MonoidAlgebra.single (1 : Gate)) =
        (yv k * xv k).map (MonoidAlgebra.single (1 : Gate)) := by
      ext i i' : 2
      refine Finsupp.ext fun g₀ => ?_
      have hcsum : ∀ (t : Finset (α k)) (f : α k → MonoidAlgebra K Gate),
          (∑ l ∈ t, f l).coeff g₀ = ∑ l ∈ t, (f l).coeff g₀ := fun t f => by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih, MonoidAlgebra.coeff_add]
      change (∑ l, MonoidAlgebra.single (1 : Gate) (yv k i l) *
          MonoidAlgebra.single (1 : Gate) (xv k l i')).coeff g₀ =
        (MonoidAlgebra.single (1 : Gate) (∑ l, yv k i l * xv k l i')).coeff g₀
      rw [hcsum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hg : g₀ = 1
      · subst hg; simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
      · simp [Ne.symm hg, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
    rw [hmul, Ring.inverse_mul_cancel _ hk.1]
    ext i i'; simp [Matrix.one_apply, MonoidAlgebra.one_def]
    split_ifs <;> simp
  let r : (Op A K Gate)ˣ := ⟨Op.ofMatrix X, Op.ofMatrix Y, hXY, hYX⟩
  have hinf := r.isUnit.map (OpAlg.inflateHom p)
  refine ⟨hinf, mount_local ⟨j, α, xv, hAt, hX, hloc.mono fun _ hk => hk.2.1⟩, ?_⟩
  rw [mount_apply, ← OpAlg.inflate_inverse p r.isUnit, Ring.inverse_unit]
  exact mount_local ⟨j, α, yv, hAt, hY, hloc.mono fun _ hk => hk.2.2⟩

end MountLemmas

end JetsExt

end Conjectures.Bsd.ShaAvJetsComplete

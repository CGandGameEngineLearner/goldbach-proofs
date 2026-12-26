import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildConsts

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Build

open IntegralOrbit Computable
variable (T : Ops)
def auxiliaryCheck (s : Input) (r : PtCode) (m : ℕ) : Bool :=
  Ops.onCurve s r && !(eqPt s.1 (mult T s r (m*2)) none)

lemma auxiliaryC {X : Type} [Primcodable X] {s : X → Input} {r : X → PtCode} {m : X → ℕ}
    (hs : Computable s) (hr : Computable r) (hm : Computable m) :
    Computable fun x => auxiliaryCheck T (s x) (r x) (m x) := by
  have h := multC T hs hr (Primrec.nat_mul.to_comp.comp hm (const 2))
  exact Primrec.and.to_comp.comp (Ops.onCurveC hs hr)
    (Primrec.not.to_comp.comp (eqPtC.comp ((fst.comp hs).pair (h.pair (const none)))))

variable {T} {K : Type} [Field K] {E : WeierstrassCurve K}
    {M : IntermediateField K (L K)} [NumberField M] {b : M} {s : Input} {v : A → L K}
    {r : PtCode} {m : ℕ} {ps : List PtCode} {d : ℕ} {R : B E}

lemma auxiliary_iff [E.IsElliptic] (h : T.Models s.1 v)
    (hw : curve v s = E.toAffine.baseChange (L K)) :
    auxiliaryCheck T s r m = true ↔
      ∃ R : B E, decodePt v r = coords R ∧ (m*2) • R ≠ 0 := by
  have : (E.toAffine.baseChange (L K)).IsElliptic := by
    change (E.map (algebraMap K (L K))).IsElliptic;infer_instance
  have hz : decodePt v none = coords (0:B E) := rfl
  simp only [auxiliaryCheck,Bool.and_eq_true,h.on_curve hw,Bool.not_eq_eq_eq_not,
    Bool.not_true,Bool.eq_false_iff,ne_eq,h.point,hz]
  constructor
  · rintro ⟨⟨R,hR⟩,he⟩
    rw [decode_mult h hw hR,coords_injective.eq_iff] at he
    exact ⟨R,hR,he⟩
  rintro ⟨R,hR,he⟩
  exact ⟨⟨R,hR⟩,by rw [decode_mult h hw hR,coords_injective.eq_iff];exact he⟩

lemma regular [NumberField K]
    (hb : valid b s.1) (hw : curve (val b) s = E.toAffine.baseChange M)
    (hw' : curve (readH b) s = E.toAffine.baseChange (L K))
    (hc : covered E m (readH b) ps)
    (hr : decodePt (readH b) r = coords R) (hR : (m*2) • R ≠ 0)
    (hd : denom T s.1 (needed T s r ps) d = true) (p : Place M) (hp : (d:𝓞 M) ∉ p.asIdeal) :
    Regular (M:=M) p (tors E m).subtype R := by
  have h : T.Models s.1 (readH b) := (T.models b hb).map M.val.toRingHom
  have hv (x) (hx : x ∈ needed T s r ps) : p.valuation M (val b x) ≤ 1 :=
    val_one hp (((denom_iff hb).mp hd).2 _ hx)
  constructor
  · have hall : ∀ y ∈ (consts T s).map (val b), p.valuation M y ≤ 1 := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact hv _ (List.mem_append_left _ (List.mem_append_left _ hx))
    rw [consts_spec (T.models b hb) hw] at hall
    constructor <;> apply hall <;> simp
  · intro t ht
    obtain ⟨P,hP,hQ⟩ := hc.code (Q:=t.val) t.property
    exact point_int hQ (fun e => ht (Subtype.ext e))
      (hv _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hP))))
  intro t
  obtain ⟨P,hP,hQ⟩ := hc.code (Q:=t.val) t.property
  have off : R + R + t.val ≠ 0 := by
    intro he
    apply hR
    rw [mul_smul,two_smul]
    have hm : m • t.val = 0 := t.property
    have hh := congrArg (fun P : B E => m • P) he
    rwa [nsmul_add,hm,add_zero,nsmul_zero] at hh
  refine point_int (h.plus hw' (h.plus hw' hr hr) hQ) off (hv _ ?_)
  exact List.mem_append_right _ (List.mem_map_of_mem hP)

end Build

end
end PRank

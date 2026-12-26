import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.UpperSpec

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

open Conjectures.CenterManuscripts

namespace Upper
open Nat.Partrec.Code Encodable

lemma robust {X : Type} [Primcodable X] {p : X → Prop} (h : REPred p) :
    ∃ r : X × ℕ → Bool, Primrec r ∧ ∀ x, p x ↔ ∃ k, r (x,k) = true := by
  obtain ⟨c,hc⟩ := exists_code.mp h
  refine ⟨fun u => (evaln u.2 c (encode u.1)).isSome,?_,?_⟩
  · open Primrec in
      exact option_isSome.comp (primrec_evaln.comp (pair (pair snd (const c)) (Primrec.encode.comp fst)))
  intro x
  have he : eval c (encode x) = (Part.assert (p x) fun _ => Part.some ()).map encode := by
    rw [hc];simp
  constructor
  · intro hp
    have hh : encode () ∈ eval c (encode x) := by
      rw [he];exact Part.mem_map _ (Part.mem_assert_iff.mpr ⟨hp,Part.mem_some _⟩)
    obtain ⟨k,hk⟩ := evaln_complete.mp hh
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨_,hk⟩⟩
  rintro ⟨k,hk⟩
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hk
  have hh := evaln_sound (x:=a) ha
  rw [he] at hh
  obtain ⟨_,h0,_⟩ := (Part.mem_map_iff _).mp hh
  exact (Part.mem_assert_iff.mp h0).choose

variable {X : Type} [Primcodable X] (lo : X × ℕ →. ℕ) (upper : X × ℕ × ℕ → Prop)

/-- Certificates use a stage of the lower enumeration and a Selmer level. -/
def good (t : X × ℕ × ℕ) :=
  ((lo (t.1,t.2.1)).bind fun k =>
    Part.assert (upper (t.1,t.2.2+2,(t.2.2+2)^(k+1))) fun _ => Part.some ()).Dom

lemma goodRE (hl : Partrec lo) (hu : REPred upper) : REPred (good lo upper) := by
  have hp : Primrec₂ (fun a b : ℕ => a^b) := by
    let step (x : ℕ) (t : ℕ × ℕ) := t.2 * x
    have hs : Primrec₂ step :=
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
    exact (Primrec.nat_rec (Primrec.const 1) hs).of_eq fun x y => by
      induction y <;> simp_all [step,pow_succ]
  have lm : Primrec fun t : (X × ℕ × ℕ) × ℕ => t.1.2.2+2 :=
    Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 2)
  have hc := hu
  unfold REPred at hc
  have u := hc.comp ((Primrec.fst.comp Primrec.fst).pair (lm.pair
    (hp.comp lm (Primrec.succ.comp Primrec.snd)))).to_comp
  exact ((hl.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).to_comp).bind u.to₂).dom_re

omit [Primcodable X] in
lemma good_iff (x : X) (t j : ℕ) :
    good lo upper (x,t,j) ↔ ∃ k ∈ lo (x,t), upper (x,j+2,(j+2)^(k+1)) := by
  simp [good,Part.dom_iff_mem,Part.mem_bind_iff,Part.mem_assert_iff]

lemma simultaneous (hl : Partrec lo) (hu : REPred upper) :
    ∃ f : X →. ℕ, Partrec f ∧ ∀ (x : X) (r : ℕ),
      (∃ a : ℕ → ℕ, Monotone a ∧ (∀ t, a t ∈ lo (x,t) ∧ a t ≤ r) ∧ ∃ N, ∀ t ≥ N, a t = r) →
      (∀ m, 2 ≤ m → ∀ N, upper (x,m,N) → m^r < N) →
      (∃ m, 2 ≤ m ∧ upper (x,m,m^(r+1))) → r ∈ f x := by
  obtain ⟨u,pu,hu⟩ := robust (goodRE lo upper hl hu)
  let test (x : X) (t : (ℕ × ℕ) × ℕ) := u ((x,t.1),t.2)
  have ht : Computable₂ test := (pu.comp ((Primrec.fst.pair
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))).to_comp.to₂
  obtain ⟨s,hs,h⟩ := FieldSysCommon.search ht
  let f (x : X) := (s x).bind (fun t => lo (x,t.1.1))
  refine ⟨f,hs.bind (hl.comp (Primrec.fst.pair
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).to_comp).to₂,?_⟩
  rintro x r ⟨a,_,ha,N,hN⟩ hg ⟨m,hm,hup⟩
  have gp : good lo upper (x,N,m-2) := by
    rw [good_iff,Nat.sub_add_cancel hm]
    exact ⟨a N,(ha N).1,by rw [hN _ le_rfl];exact hup⟩
  obtain ⟨k,hk⟩ := (hu _).mp gp
  obtain ⟨⟨⟨t,j⟩,i⟩,hs',ht'⟩ := h x ⟨((N,m-2),k),hk⟩
  obtain ⟨b,hb,hup'⟩ := (good_iff lo upper x t j).mp ((hu _).mpr ⟨i,ht'⟩)
  have hbr : b ≤ r := (Part.mem_unique hb (ha t).1).symm ▸ (ha t).2
  have e : b = r := by
    have hlt := hg (j+2) (by omega) _ hup'
    have hr := (Nat.pow_lt_pow_iff_right (show 1 < j+2 by omega)).mp hlt
    omega
  exact Part.mem_bind_iff.mpr ⟨_,hs',e ▸ hb⟩
end Upper

theorem upper_search (h : UpperSpec) : Target := by
  obtain ⟨lo,hl,hlo⟩ := FieldRankLowerSearch
  obtain ⟨upper,hu,hup⟩ := h
  obtain ⟨f,hf,hf'⟩ := Upper.simultaneous lo upper hl hu
  refine ⟨f,hf,?_⟩
  intro K _ _ a l ha b c d e g E hE hp
  have hU := @hup K _ _ a l ha b c d e g hE
  refine ⟨rk E,hf' _ _ (@hlo K _ _ a l ha b c d e g hE)
    (fun m hm N => (hU m hm N).1) ?_,rfl⟩
  obtain ⟨m,hm,hsmall⟩ := small E (countLaw K E) hp
  exact ⟨m,hm,(hU m hm _).2 hsmall⟩


end
end PRank

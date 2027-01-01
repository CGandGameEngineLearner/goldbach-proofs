import Mathlib

noncomputable section
open scoped BigOperators ComplexConjugate
namespace AT2
variable {G : Type} [Group G]

def R (a : G) (f : G → ℂ) (x : G) := f (x * a)
def Cyc (p : G → ℂ) := Submodule.span ℂ (Set.range fun a : G => R a p)
def Stable (V : Submodule ℂ (G → ℂ)) : Prop := ∀ a : G, ∀ f ∈ V, R a f ∈ V
def Irr (V : Submodule ℂ (G → ℂ)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ (G → ℂ), W ≤ V → Stable W → W = ⊥ ∨ W = V

lemma cyc_mem (p : G → ℂ) : p ∈ Cyc p := by
  apply Submodule.subset_span
  exact ⟨1, by ext x; simp [R]⟩

lemma stable_cyc (p : G → ℂ) : Stable (Cyc p) := by
  intro a f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨b, rfl⟩ := hf
    apply Submodule.subset_span
    exact ⟨a * b, by ext x; simp [R, mul_assoc]⟩
  | zero => exact (Cyc p).zero_mem
  | add _ _ _ _ ha hb => exact (Cyc p).add_mem ha hb
  | smul c _ _ ha => exact (Cyc p).smul_mem c ha

def Left (D : Subgroup G) (f : G → ℂ) : Prop := ∀ d ∈ D, ∀ x : G, f (d * x) = f x
def Right (L : Subgroup G) (f : G → ℂ) : Prop := ∀ l ∈ L, ∀ x : G, f (x * l) = f x

lemma left_cyc {D : Subgroup G} {p f : G → ℂ} (hp : Left D p) (hf : f ∈ Cyc p) :
    Left D f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨b, rfl⟩ := hf
    intro d hd x
    simp only [R, mul_assoc, hp d hd]
  | zero => exact fun _ _ _ => rfl
  | add _ _ _ _ ha hb =>
    intro d hd x
    simp only [Pi.add_apply, ha d hd, hb d hd]
  | smul c _ _ ha =>
    intro d hd x
    simp only [Pi.smul_apply, ha d hd]

structure Model (G : Type) [Group G] where
  D : Subgroup G
  K : Subgroup G
  s : K →* ℂˣ
  sign : ∀ k : K, (s k : ℂ) = 1 ∨ (s k : ℂ) = -1
  compat : ∀ k : K, (k : G) ∈ D → s k = 1
  other : ∀ x : G, ¬ (∃ k : K, x * (k : G)⁻¹ ∈ D) →
    ∃ k : K, (s k : ℂ) ≠ 1 ∧ x * (k : G) * x⁻¹ ∈ D
  B : Subgroup K
  normal : B.Normal
  small : B.FiniteIndex
  deep : B ≤ s.ker
  central : ∀ k : K, (k : G) ∈ D → k ∈ B → k ∈ Subgroup.center K
  comm : ∀ L : Subgroup G, L ≤ K → (L.subgroupOf K).FiniteIndex → ∀ a : G,
    ((L.comap (MulAut.conj a).toMonoidHom).subgroupOf K).FiniteIndex

namespace Model
variable (M : Model G)

open Classical in
def p (x : G) : ℂ :=
  if h : ∃ k : M.K, x * (k : G)⁻¹ ∈ M.D then (M.s h.choose : ℂ) else 0

lemma p_of {x : G} (k : M.K) (hx : x * (k : G)⁻¹ ∈ M.D) : M.p x = (M.s k : ℂ) := by
  have h : ∃ j : M.K, x * (j : G)⁻¹ ∈ M.D := ⟨k,hx⟩
  rw [p, dite_eq_left h]
  have eq := M.compat (h.choose * k⁻¹) (by
    change ((h.choose : G) * (k : G)⁻¹) ∈ M.D
    simpa [mul_assoc] using M.D.mul_mem (M.D.inv_mem h.choose_spec) hx)
  rw [map_mul, map_inv, mul_inv_eq_one] at eq
  rw [eq]

lemma p_K (k : M.K) : M.p k = (M.s k : ℂ) := M.p_of k (by simp)
lemma p_one : M.p 1 = 1 := by simpa using M.p_K 1
lemma p_ne : M.p ≠ 0 := fun h => one_ne_zero (M.p_one.symm.trans (congrFun h 1))

lemma p_support {x : G} (hx : M.p x ≠ 0) : ∃ k : M.K, x * (k : G)⁻¹ ∈ M.D := by
  by_contra h
  exact hx (by rw [p, dite_eq_right h])

lemma p_left : Left M.D M.p := by
  intro d hd x
  by_cases h : ∃ k : M.K, x * (k : G)⁻¹ ∈ M.D
  · obtain ⟨k,hk⟩ := h
    rw [M.p_of k hk, M.p_of k (x := d * x) (by rw [mul_assoc]; exact M.D.mul_mem hd hk)]
  · have hn : ¬∃ k : M.K, d * x * (k : G)⁻¹ ∈ M.D := by
      rintro ⟨k,hk⟩
      exact h ⟨k, by simpa [mul_assoc] using M.D.mul_mem (M.D.inv_mem hd) hk⟩
    rw [p, dite_eq_right hn, p, dite_eq_right h]

def TypeLine (f : G → ℂ) : Prop := ∀ k : M.K, ∀ x : G, f (x * k) = (M.s k : ℂ) * f x

lemma p_type : M.TypeLine M.p := by
  intro a x
  by_cases h : ∃ k : M.K, x * (k : G)⁻¹ ∈ M.D
  · obtain ⟨k,hk⟩ := h
    rw [M.p_of k hk, M.p_of (k * a) (x := x * a) (by simpa [mul_assoc] using hk)]
    simp [mul_comm]
  · have hn : ¬∃ k : M.K, x * a * (k : G)⁻¹ ∈ M.D := by
      rintro ⟨k,hk⟩
      exact h ⟨k * a⁻¹, by simpa [mul_assoc] using hk⟩
    rw [p, dite_eq_right hn, p, dite_eq_right h, mul_zero]

lemma unique {f : G → ℂ} (hf : Left M.D f) (hs : M.TypeLine f) : f = f 1 • M.p := by
  ext x
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : ∃ k : M.K, x * (k : G)⁻¹ ∈ M.D
  · obtain ⟨k,hk⟩ := h
    have h1 := hf _ hk k
    rw [inv_mul_cancel_right] at h1
    have h2 := hs k 1
    rw [one_mul] at h2
    rw [M.p_of k hk, h1, h2, mul_comm]
  · obtain ⟨k, hk, hd⟩ := M.other x h
    have e := hf _ hd x
    rw [inv_mul_cancel_right, hs] at e
    have hz : f x = 0 := by
      by_contra hn
      exact hk (mul_right_cancel₀ hn (e.trans (one_mul (f x)).symm))
    rw [hz, p, dite_eq_right h, mul_zero]

lemma sign_conj (k : M.K) : conj (M.s k : ℂ) * (M.s k : ℂ) = 1 := by
  rcases M.sign k with h | h <;> simp [h]

lemma p_rightB (k : M.K) (hk : k ∈ M.B) (x : G) : M.p (x * k) = M.p x := by
  rw [M.p_type k x, show M.s k = 1 from M.deep hk, Units.val_one, one_mul]

end Model
end AT2
end
noncomputable section
open scoped BigOperators ComplexConjugate
namespace AT2.Model
variable {G : Type} [Group G] (M : Model G)

local instance quotientProjection {H : Type} [Group H] {J : Subgroup H} [J.FiniteIndex] :
    Fintype (H ⧸ J) := Subgroup.fintypeQuotientOfFiniteIndex

def J (L : Subgroup G) (a : G) : Subgroup M.K :=
  (L.comap (MulAut.conj a).toMonoidHom).subgroupOf M.K

lemma jmem {L : Subgroup G} {a : G} {k : M.K} :
    k ∈ M.J L a ↔ a * (k : G) * a⁻¹ ∈ L := Iff.rfl

variable {L : Subgroup G} {a : G}

lemma proj_weight {f : G → ℂ} (hf : Right L f) (hj : M.J L a ≤ M.B)
    (x : G) (k k' : M.K) (he : (k : M.K ⧸ M.J L a) = ↑k') :
    conj (M.s k : ℂ) * f (x * k * a⁻¹) = conj (M.s k' : ℂ) * f (x * k' * a⁻¹) := by
  have h := QuotientGroup.eq.mp he
  have e : M.s (k⁻¹ * k') = 1 := M.deep (hj h)
  rw [map_mul, map_inv, inv_mul_eq_one] at e
  have hf' := hf _ (M.jmem.mp h) (x * k * a⁻¹)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hf'
  rw [show x * (k : G) * a⁻¹ * (a * ((k : G)⁻¹ * k') * a⁻¹) = x * k' * a⁻¹ by group] at hf'
  rw [e, hf']

def proj (L : Subgroup G) (a : G) [(M.J L a).FiniteIndex] (f : G → ℂ) : G → ℂ :=
  ∑ z : M.K ⧸ M.J L a, conj (M.s (Quotient.out z) : ℂ) • R (((Quotient.out z : M.K) : G) * a⁻¹) f

lemma proj_app [(M.J L a).FiniteIndex] (f : G → ℂ) (x : G) :
    M.proj L a f x = ∑ z : M.K ⧸ M.J L a,
      conj (M.s (Quotient.out z) : ℂ) * f (x * ((Quotient.out z : M.K) : G) * a⁻¹) := by
  simp only [proj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R, mul_assoc]

lemma proj_type [(M.J L a).FiniteIndex] {f : G → ℂ} (hf : Right L f)
    (hj : M.J L a ≤ M.B) : M.TypeLine (M.proj L a f) := by
  intro b x
  rw [M.proj_app, M.proj_app, Finset.mul_sum]
  let e : Equiv.Perm (M.K ⧸ M.J L a) := MulAction.toPerm b
  apply Fintype.sum_equiv e
  intro z
  let k : M.K := Quotient.out z
  have he : ((b * k : M.K) : M.K ⧸ M.J L a) = ↑(Quotient.out (e z)) := by
    rw [QuotientGroup.out_eq']
    change b • (k : M.K ⧸ M.J L a) = b • z
    rw [show (k : M.K ⧸ M.J L a) = z from QuotientGroup.out_eq' z]
  rw [← M.proj_weight hf hj x _ _ he, map_mul, Units.val_mul, map_mul,
      Subgroup.coe_mul, ← mul_assoc x, ← mul_assoc (M.s b : ℂ), ← mul_assoc (M.s b : ℂ),
      mul_comm (M.s b : ℂ) (conj (M.s b : ℂ)), M.sign_conj, one_mul]

lemma proj_zero [(M.J L a).FiniteIndex] {f : G → ℂ} {W : Submodule ℂ (G → ℂ)}
    (hle : W ≤ Cyc M.p) (hw : Stable W) (hpn : M.p ∉ W) (hfw : f ∈ W)
    (hf : Right L f) (hj : M.J L a ≤ M.B) :
    M.proj L a f 1 = 0 := by
  have hmem : M.proj L a f ∈ W := by
    unfold proj
    exact W.sum_mem fun _ _ => W.smul_mem _ (hw _ f hfw)
  have he := M.unique (left_cyc M.p_left (hle hmem)) (M.proj_type hf hj)
  by_contra hn
  apply hpn
  have hm : M.proj L a f 1 • M.p ∈ W := he ▸ hmem
  have h := W.smul_mem (M.proj L a f 1)⁻¹ hm
  rwa [inv_smul_smul₀ hn] at h

end AT2.Model
end
noncomputable section
open scoped ComplexConjugate
namespace AT2.Model
variable {G : Type} [Group G] (M : Model G)
variable {L : Subgroup G} {a : G}

def piK (L : Subgroup G) (a : G) (q : M.K ⧸ M.J L a) :
    DoubleCoset.Quotient (M.D : Set G) (L : Set G) := DoubleCoset.mk M.D L (((Quotient.out q : M.K) : G) * a⁻¹)

lemma piK_mk (L : Subgroup G) (a : G) (k : M.K) :
    M.piK L a k = DoubleCoset.mk M.D L ((k : G) * a⁻¹) := by
  let z : M.K ⧸ M.J L a := k
  have h : (Quotient.out z)⁻¹ * k ∈ M.J L a :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' z)
  apply DoubleCoset.eq.mpr
  refine ⟨1, M.D.one_mem, _, M.jmem.mp h, ?_⟩
  change (k : G) * a⁻¹ = 1 * (((Quotient.out z : M.K) : G) * a⁻¹) *
    (a * (((Quotient.out z : M.K) : G)⁻¹ * k) * a⁻¹)
  group

def SmallAt (L : Subgroup G) (a : G) : Prop :=
  ∀ l ∈ L, ∃ k : M.K, k ∈ M.B ∧ (k : G) = a⁻¹ * l * a

lemma small_j (hs : M.SmallAt L a) : M.J L a ≤ M.B := by
  intro k hk
  obtain ⟨j,hj,e⟩ := hs _ (M.jmem.mp hk)
  have e' : j = k := Subtype.ext (by rw [e]; group)
  rwa [← e']

lemma fibre_orbit (hs : M.SmallAt L a) (k : M.K) :
    {q : M.K ⧸ M.J L a | M.piK L a q = M.piK L a k} =
      MulAction.orbit (M.D.subgroupOf M.K) (k : M.K ⧸ M.J L a) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | _ z =>
    rw [Set.mem_ofPred, M.piK_mk, M.piK_mk, eq_comm, DoubleCoset.eq, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨d,hd,l,hl,e⟩
      have h1 : a⁻¹ * l * a ∈ M.K := by
        obtain ⟨j,_,e'⟩ := hs l hl
        rw [← e']
        exact j.2
      have hdK : d ∈ M.K := by
        have he : d = (z : G) * (a⁻¹ * l * a)⁻¹ * (k : G)⁻¹ := by
          have h : (z : G) = d * ((k : G) * a⁻¹) * l * a := by rw [← e]; group
          rw [h]; group
        rw [he]; exact M.K.mul_mem (M.K.mul_mem z.2 (M.K.inv_mem h1)) (M.K.inv_mem k.2)
      refine ⟨⟨⟨d, hdK⟩, hd⟩, ?_⟩
      change ((⟨d,hdK⟩ * k : M.K) : M.K ⧸ M.J L a) = ↑z
      apply QuotientGroup.eq.mpr
      apply M.jmem.mpr
      change a * ((d * (k : G))⁻¹ * (z : G)) * a⁻¹ ∈ L
      have he : (z : G) = d * ((k : G) * a⁻¹) * l * a := by rw [← e]; group
      rw [he, show a * ((d * (k : G))⁻¹ * (d * ((k : G) * a⁻¹) * l * a)) * a⁻¹ = l by group]
      exact hl
    · rintro ⟨d,hd⟩
      change ((d.val * k : M.K) : M.K ⧸ M.J L a) = ↑z at hd
      refine ⟨d.val, d.property, _, M.jmem.mp (QuotientGroup.eq.mp hd), ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group

lemma stab (hs : M.SmallAt L a) (k : M.K) :
    MulAction.stabilizer (M.D.subgroupOf M.K) (k : M.K ⧸ M.J L a) =
      (M.J L a).subgroupOf (M.D.subgroupOf M.K) := by
  let _ := M.normal
  ext d
  rw [MulAction.mem_stabilizer_iff, eq_comm]
  change (k : M.K ⧸ M.J L a) = ↑(d.val * k) ↔ d.val ∈ M.J L a
  rw [QuotientGroup.eq]
  constructor
  · intro h
    have hb := M.small_j hs h
    have hd : d.val ∈ M.B := by
      have hn := Subgroup.Normal.conj_mem _ hb k
      simpa [mul_assoc] using hn
    rwa [← Subgroup.mem_center_iff.mp (M.central d.val d.property hd) k, inv_mul_cancel_left] at h
  · intro h
    rw [← Subgroup.mem_center_iff.mp (M.central d.val d.property (M.small_j hs h)) k,
        inv_mul_cancel_left]
    exact h

lemma fibre_card (hs : M.SmallAt L a) (q : M.K ⧸ M.J L a) :
    Nat.card {z : M.K ⧸ M.J L a // M.piK L a z = M.piK L a q} =
      Nat.card ((M.D.subgroupOf M.K) ⧸ (M.J L a).subgroupOf (M.D.subgroupOf M.K)) := by
  induction q using QuotientGroup.induction_on with
  | _ k =>
    change Nat.card ↥{z : M.K ⧸ M.J L a | M.piK L a z = M.piK L a k} = _
    rw [M.fibre_orbit hs, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ _), M.stab hs]

end AT2.Model
end
noncomputable section
open scoped ComplexConjugate
namespace AT2.Model
variable {G : Type} [Group G] (M : Model G)
variable {L : Subgroup G} {a : G}
local instance quotientPairing {H : Type} [Group H] {J : Subgroup H} [J.FiniteIndex] :
    Fintype (H ⧸ J) := Subgroup.fintypeQuotientOfFiniteIndex

lemma p_translate_right (hs : M.SmallAt L a) : Right L (R a M.p) := by
  intro l hl x
  obtain ⟨k,hk,he⟩ := hs l hl
  have h := M.p_rightB _ hk (x * a)
  rw [he, show x * a * (a⁻¹ * l * a) = x * l * a by group] at h
  exact h

lemma eval_out {f : G → ℂ} (hf : Left M.D f) (hr : Right L f) (x : G) :
    f (DoubleCoset.mk M.D L x).out = f x := by
  obtain ⟨d,hd,l,hl,he⟩ := DoubleCoset.mk_out_eq_mul M.D L x
  rw [he, hr l hl, hf d hd]

lemma p_in_image (_hs : M.SmallAt L a) (x : DoubleCoset.Quotient (M.D : Set G) (L : Set G))
    (hn : M.p (x.out * a) ≠ 0) : ∃ q : M.K ⧸ M.J L a, M.piK L a q = x := by
  obtain ⟨k,hk⟩ := M.p_support hn
  refine ⟨k, ?_⟩
  rw [M.piK_mk]
  exact (DoubleCoset.eq.mpr ⟨_,hk,1,L.one_mem, by group⟩).trans (DoubleCoset.out_eq' x)

lemma pair_zero [(M.J L a).FiniteIndex] (hs : M.SmallAt L a)
    (S : Finset (DoubleCoset.Quotient (M.D : Set G) (L : Set G))) (hS : ∀ z, M.piK L a z ∈ S)
    {f : G → ℂ} (hf : Left M.D f) (hr : Right L f) (hz : M.proj L a f 1 = 0) :
    ∑ x ∈ S, conj (M.p (x.out * a)) * f x.out = 0 := by
  classical
  let F := fun x : DoubleCoset.Quotient (M.D : Set G) (L : Set G) => conj (M.p (x.out * a)) * f x.out
  let n := Nat.card ((M.D.subgroupOf M.K) ⧸ (M.J L a).subgroupOf (M.D.subgroupOf M.K))
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  have aux : ∀ q : M.K ⧸ M.J L a, F (M.piK L a q) =
      conj (M.s (Quotient.out q) : ℂ) * f (((Quotient.out q : M.K) : G) * a⁻¹) := by
    intro q
    let x := ((Quotient.out q : M.K) : G) * a⁻¹
    have hl : Left M.D (R a M.p) := by
      intro d hd y
      simp only [R, mul_assoc, M.p_left d hd]
    change conj (R a M.p (DoubleCoset.mk M.D L x).out) * f (DoubleCoset.mk M.D L x).out = _
    rw [M.eval_out hl (M.p_translate_right hs), M.eval_out hf hr]
    simp only [R, x, inv_mul_cancel_right, M.p_K]
  apply (mul_eq_zero.mp (show (n : ℂ) * ∑ x ∈ S, F x = 0 from ?_)).resolve_left hn
  rw [Finset.mul_sum]
  calc
    _ = ∑ x ∈ S, ∑ q : M.K ⧸ M.J L a with M.piK L a q = x, F x := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases he : ∃ q, M.piK L a q = x
      · obtain ⟨q,rfl⟩ := he
        have hh := M.fibre_card hs q
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hh
        rw [hh]
      · have hp : M.p (x.out * a) = 0 := by
          by_contra h
          exact he (M.p_in_image hs x h)
        simp [F, hp]
    _ = ∑ q : M.K ⧸ M.J L a, F (M.piK L a q) :=
      Finset.sum_fiberwise_of_maps_to' (fun q _ => hS q) F
    _ = M.proj L a f 1 := by simp only [M.proj_app, one_mul, aux]
    _ = 0 := hz

end AT2.Model
end
noncomputable section
open scoped ComplexConjugate
namespace AT2.Model
variable {G : Type} [Group G] (M : Model G)
local instance quotientIrred {H : Type} [Group H] {J : Subgroup H} [J.FiniteIndex] :
    Fintype (H ⧸ J) := Subgroup.fintypeQuotientOfFiniteIndex

lemma common (T : Finset G) : ∃ L : Subgroup G, L ≤ M.K ∧ (L.subgroupOf M.K).FiniteIndex ∧
    ∀ a ∈ T, M.SmallAt L a := by
  let H := M.B.map M.K.subtype
  have hH : H ≤ M.K := by
    rintro _ ⟨b,_,rfl⟩
    exact b.2
  have hi : (H.subgroupOf M.K).FiniteIndex := by
    change ((M.B.map M.K.subtype).comap M.K.subtype).FiniteIndex
    rw [Subgroup.comap_map_eq_self_of_injective M.K.subtype_injective]
    exact M.small
  let F := fun a : G => M.J H a⁻¹
  let U := ⨅ a ∈ T, F a
  have hu : U.FiniteIndex := Subgroup.finiteIndex_iInf' F (fun a _ => M.comm H hH hi a⁻¹)
  refine ⟨U.map M.K.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨b,_,rfl⟩
    exact b.2
  · change ((U.map M.K.subtype).comap M.K.subtype).FiniteIndex
    rw [Subgroup.comap_map_eq_self_of_injective M.K.subtype_injective]
    exact hu
  · intro a ha l hl
    obtain ⟨b,hb,rfl⟩ := hl
    have hba : b ∈ F a := (iInf₂_le a ha : U ≤ F a) hb
    have he := M.jmem.mp hba
    rw [inv_inv] at he
    exact he

lemma right_sum {T : Finset G} {L : Subgroup G} (hs : ∀ a ∈ T, M.SmallAt L a)
    (c : G → ℂ) : Right L (∑ a ∈ T, c a • R a M.p) := by
  intro l hl x
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro a ha
  simp only [Pi.smul_apply, M.p_translate_right (hs a ha) l hl]

lemma expr {f : G → ℂ} (hf : f ∈ Cyc M.p) :
    ∃ (T : Finset G) (c : G → ℂ), f = ∑ a ∈ T, c a • R a M.p := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  exact ⟨c.support,c,hc.symm⟩

lemma vector_zero {W : Submodule ℂ (G → ℂ)} (hle : W ≤ Cyc M.p) (hw : Stable W)
    (hpn : M.p ∉ W) {f : G → ℂ} (hfw : f ∈ W) : f = 0 := by
  classical
  obtain ⟨T,c,hc⟩ := M.expr (hle hfw)
  obtain ⟨L, hL, hI, hs⟩ := M.common T
  have hf := left_cyc M.p_left (hle hfw)
  have hr : Right L f := hc.symm ▸ M.right_sum hs c
  let _ : ∀ a, (M.J L a).FiniteIndex := M.comm L hL hI
  let S := T.biUnion fun a => Finset.univ.image (M.piK L a)
  have hS (a : G) (ha : a ∈ T) (q : M.K ⧸ M.J L a) : M.piK L a q ∈ S :=
    Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
  have hpair (a : G) (ha : a ∈ T) : ∑ x ∈ S, conj (M.p (x.out * a)) * f x.out = 0 :=
    M.pair_zero (hs a ha) S (hS a ha) hf hr
      (M.proj_zero hle hw hpn hfw hr (M.small_j (hs a ha)))
  have hz : ∑ x ∈ S, conj (f x.out) * f x.out = 0 := by
    calc
      _ = ∑ x ∈ S, ∑ a ∈ T, conj (c a) * (conj (M.p (x.out * a)) * f x.out) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        conv => lhs; lhs; rw [hc, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, R, map_sum, map_mul, Finset.sum_mul, mul_assoc]
      _ = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun a ha => by rw [← Finset.mul_sum, hpair a ha, mul_zero]
  have hn : ∑ x ∈ S, Complex.normSq (f x.out) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, ← hz]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, Complex.mul_conj]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => Complex.normSq_nonneg (f x.out))).mp hn
  ext y
  let x := DoubleCoset.mk M.D L y
  change f y = 0
  rw [← M.eval_out hf hr y]
  change f x.out = 0
  by_cases hx : x ∈ S
  · exact Complex.normSq_eq_zero.mp (hzero x hx)
  · rw [hc, Finset.sum_apply]
    refine Finset.sum_eq_zero ?_
    intro a ha
    have hp : M.p (x.out * a) = 0 := by
      by_contra he
      obtain ⟨q,eq⟩ := M.p_in_image (hs a ha) x he
      exact hx (eq ▸ hS a ha q)
    simp only [Pi.smul_apply, smul_eq_mul, R, hp, mul_zero]

lemma irreducible : Irr (Cyc M.p) := by
  refine ⟨⟨⟨⟨M.p,cyc_mem M.p⟩, 0, fun h => M.p_ne (congrArg Subtype.val h)⟩⟩, ?_⟩
  intro W hle hw
  by_cases hp : M.p ∈ W
  · right
    exact le_antisymm hle (Submodule.span_le.mpr (by
      rintro _ ⟨a,rfl⟩
      exact hw a _ hp))
  · left
    exact eq_bot_iff.mpr fun _ h => M.vector_zero hle hw hp h

end AT2.Model
end
noncomputable section
namespace AT2

variable {G : Type} [Group G]

def Stab (f : G → ℂ) : Subgroup G where
  carrier := {a | ∀ x : G, f (x * a) = f x}
  one_mem' := fun x => by rw [mul_one]
  mul_mem' := by
    intro a b ha hb x
    rw [← mul_assoc, hb, ha]
  inv_mem' := by
    intro a ha x
    simpa using (ha (x * a⁻¹)).symm

lemma const_zero (N : Subgroup G) (c : ∀ u v : N, u * v = v * u)
    (D L : Subgroup G) (f : G → ℂ) (hD : Left D f) (hL : Right L f)
    (g : G) (anti : ∃ n : N, ∀ x : G, f (x * n * g) = - f (x * g)) :
    let H := (D.comap N.subtype) ⊔ ((L.map (MulAut.conj g).toMonoidHom).comap N.subtype)
    ∀ S : Finset (N ⧸ H), (∀ x : N ⧸ H, x ∈ S) →
      ∑ x ∈ S, f ((Quotient.out x).val * g) = 0 := by
  intro H S hS
  let F : N → ℂ := fun u => f (u.val * g)
  have hH : H ≤ Stab F := by
    refine sup_le ?_ ?_
    · intro d hd x
      change F (x * d) = F x
      rw [c x d]
      exact (show f ((d : G) * x * g) = f (x.val * g) by rw [mul_assoc, hD d.val hd])
    · intro d hd x
      obtain ⟨l,hl,he⟩ := hd
      change g * l * g⁻¹ = (d : G) at he
      change f ((x : G) * d * g) = f (x.val * g)
      rw [← he, show (x : G) * (g * l * g⁻¹) * g = x.val * g * l by group, hL l hl]
  have lift (x y : N) (he : (x : N ⧸ H) = ↑y) : F x = F y := by
    have h := hH (QuotientGroup.eq.mp he)
    simpa using (h x).symm
  obtain ⟨n, hn⟩ := anti
  let e : Equiv.Perm (N ⧸ H) := MulAction.toPerm n
  have hz : ∑ x ∈ S, F (Quotient.out x) = ∑ x ∈ S, -F (Quotient.out x) := by
    symm
    apply Finset.sum_bijective e e.bijective (fun _ => iff_of_true (hS _) (hS _))
    intro x _
    have he : ((n * Quotient.out x : N) : N ⧸ H) = ↑(Quotient.out (e x)) := by
      rw [QuotientGroup.out_eq']
      change n • ((Quotient.out x : N) : N ⧸ H) = n • x
      rw [QuotientGroup.out_eq']
    rw [← lift _ _ he, c n]
    exact (hn (Quotient.out x).val).symm
  rw [Finset.sum_neg_distrib] at hz
  exact CharZero.eq_neg_self_iff.mp hz

namespace Model
variable (M : Model G)

def Flips (N : Subgroup G) : Prop :=
  ∀ y : G, ∃ n : N, ∃ k : M.K, n.val * y = y * k ∧ (M.s k : ℂ) = -1

lemma vanishes (N : Subgroup G) (c : ∀ u v : N, u * v = v * u)
    (D : Subgroup G) (hD : D ≤ M.D) (hf : M.Flips N) {f : G → ℂ} (hmem : f ∈ Cyc M.p) :
    ∃ L : Subgroup G, L ≤ M.K ∧ (L.subgroupOf M.K).FiniteIndex ∧ Right L f ∧
    ∀ g : G,
      let H := D.comap N.subtype ⊔ ((L.map (MulAut.conj g).toMonoidHom).comap N.subtype)
      ∀ S : Finset (N ⧸ H), (∀ x : N ⧸ H, x ∈ S) →
        ∑ x ∈ S, f ((Quotient.out x).val * g) = 0 := by
  obtain ⟨T,r,rfl⟩ := M.expr hmem
  obtain ⟨L,hL,hI,hs⟩ := M.common T
  refine ⟨L,hL,hI,M.right_sum hs r,?_⟩
  intro g H S hu
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro a ha
  rw [← Finset.mul_sum]
  have hl : Left D (R a M.p) := by
    intro d hd x
    simp only [R, mul_assoc, M.p_left d (hD hd)]
  have anti : ∃ n : N, ∀ x : G, R a M.p (x * n * g) = -R a M.p (x * g) := by
    obtain ⟨n,k,he,hk⟩ := hf (g * a)
    refine ⟨n, fun x => ?_⟩
    simp only [R, mul_assoc]
    rw [he, ← mul_assoc x (g * a), M.p_type, hk, neg_one_mul]
  rw [const_zero N c D L _ hl (M.p_translate_right (hs a ha)) g anti S hu, mul_zero]

end Model
end AT2
end
noncomputable section

namespace AT2.Model
variable {G H : Type} [Group G] [Group H] (M : Model G)
variable {U : Subgroup H} {ι : H →* G}

def Good (U : Subgroup H) (ι : H →* G) : Prop :=
  (∀ h ∈ U, ∃ k : M.K, k.val = ι h ∧ M.s k = 1) ∧
  ∀ k : M.K, ∃ h ∈ U, ∀ x : H, k.val * ι x = ι (h * x * h⁻¹) * k.val

lemma fixed (hg : M.Good U ι) (h : H) (hh : h ∈ U) : R (ι h) M.p = M.p := by
  obtain ⟨k,e,hk⟩ := hg.1 h hh
  ext x
  unfold R
  rw [← e, M.p_type, hk, Units.val_one, one_mul]

def heck (U : Subgroup H) (ι : H →* G) (ker : H → ℂ) (p : G → ℂ) (x : G) :=
  ∑' z : H ⧸ U, ker (Quotient.out z) * p (x * ι (Quotient.out z))

def Bi (U : Subgroup H) (ker : H → ℂ) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ x : H, ker (a * x * b) = ker x

lemma heck_type (hg : M.Good U ι) {ker : H → ℂ} (hb : Bi U ker) :
    M.TypeLine (heck U ι ker M.p) := by
  intro k x
  obtain ⟨h,hh,eh⟩ := hg.2 k
  let e : Equiv.Perm (H ⧸ U) := MulAction.toPerm h
  unfold heck
  rw [← tsum_mul_left]
  refine Eq.trans ?_ (e.tsum_eq _)
  apply tsum_congr
  intro z
  let t : H := Quotient.out z
  let u : H := (h * t)⁻¹ * Quotient.out (e z)
  have hu : u ∈ U := by
    apply QuotientGroup.eq.mp
    rw [QuotientGroup.out_eq']
    change h • (t : H ⧸ U) = h • z
    rw [show (t : H ⧸ U) = z from QuotientGroup.out_eq' z]
  have he : Quotient.out (e z) = h * t * u := by unfold u; group
  have hy : ∀ y, M.p (y * ι u) = M.p y := fun y => congrFun (M.fixed hg u hu) y
  have hi : ∀ y, M.p (y * ι h⁻¹) = M.p y := fun y => congrFun (M.fixed hg h⁻¹ (U.inv_mem hh)) y
  change ker t * M.p (x * k.val * ι t) =
    (M.s k : ℂ) * (ker (Quotient.out (e z)) * M.p (x * ι (Quotient.out (e z))))
  rw [he, hb h hh u hu t, map_mul ι (h * t) u, ← mul_assoc x, hy,
      mul_assoc x k.val, eh t, ← mul_assoc x, M.p_type, map_mul ι (h * t) h⁻¹,
      ← mul_assoc x, hi, mul_left_comm]

lemma hecke_eigen (hg : M.Good U ι) {ker : H → ℂ} (hb : Bi U ker) :
    ∃ c : ℂ, ∀ x : G, heck U ι ker M.p x = c * M.p x := by
  have hL : Left M.D (heck U ι ker M.p) := by
    intro d hd x
    simp only [heck, mul_assoc, M.p_left d hd]
  exact ⟨_, fun x => congrFun (M.unique hL (M.heck_type hg hb)) x⟩

end AT2.Model
end
noncomputable section
namespace AT2.Model
variable {G : Type} [Group G] (M : Model G)

structure Char (M : Model G) where
  χ : G →* ℂˣ
  sign : ∀ x, χ x = 1 ∨ χ x = -1
  rat : ∀ d ∈ M.D, χ d = 1
  wild : ∀ T : Finset G, ∃ h : G, χ h = -1 ∧
    ∀ a ∈ T, ∃ k : M.K, a⁻¹ * h * a = k.val ∧ M.s k = 1

variable (C : M.Char)

lemma Char.idx (C : M.Char) : (C.χ.comp M.K.subtype).ker.FiniteIndex := by
  let t := C.χ.comp M.K.subtype
  have hf : (t.range : Set ℂˣ).Finite := by
    refine (Set.Finite.insert 1 (Set.finite_singleton (-1 : ℂˣ))).subset ?_
    rintro _ ⟨k,rfl⟩
    exact C.sign k
  let _ := hf.to_subtype
  exact Subgroup.finiteIndex_ker t

def twist (C : M.Char) : Model G where
  D := M.D
  K := M.K
  s := (C.χ.comp M.K.subtype) * M.s
  sign := by
    intro k
    change ((C.χ (k : G) * M.s k : ℂˣ) : ℂ) = 1 ∨
        ((C.χ (k : G) * M.s k : ℂˣ) : ℂ) = -1
    rcases C.sign k with h | h <;> rcases M.sign k with e | e <;> simp [h,e]
  compat := by
    intro k hk
    exact show C.χ k.val * M.s k = 1 by rw [C.rat _ hk, M.compat k hk, one_mul]
  other := by
    intro x hx
    obtain ⟨k,hk,hd⟩ := M.other x hx
    have hc := C.rat _ hd
    rw [map_mul, map_mul, map_inv, mul_comm (C.χ x), mul_assoc, mul_inv_cancel, mul_one] at hc
    refine ⟨k, ?_, hd⟩
    change ((C.χ (k : G) * M.s k : ℂˣ) : ℂ) ≠ 1
    rwa [hc, one_mul]
  B := M.B ⊓ (C.χ.comp M.K.subtype).ker
  normal := by
    let _ := M.normal
    infer_instance
  small := by
    let _ := M.small
    let _ := Char.idx M C
    infer_instance
  deep := by
    intro k hk
    change C.χ k.val * M.s k = 1
    rw [show C.χ k.val = 1 from hk.2, show M.s k = 1 from M.deep hk.1, one_mul]
  central := fun k hd hb => M.central k hd hb.1
  comm := M.comm

lemma twist_p (C : M.Char) (x : G) :
    (M.twist C).p x = (C.χ x : ℂ) * M.p x := by
  by_cases h : ∃ k : M.K, x * (k : G)⁻¹ ∈ M.D
  · obtain ⟨k,hk⟩ := h
    rw [M.p_of k hk, (M.twist C).p_of k hk]
    have hχ := C.rat _ hk
    rw [map_mul, map_inv, mul_inv_eq_one] at hχ
    rw [hχ]
    rfl
  · have hn : ¬∃ k : (M.twist C).K, x * (k : G)⁻¹ ∈ (M.twist C).D := h
    rw [p, dite_eq_right hn, p, dite_eq_right h, mul_zero]

lemma distinct (C : M.Char) : Cyc M.p ≠ Cyc (M.twist C).p := by
  classical
  intro he
  have hm : (M.twist C).p ∈ Cyc M.p := he.symm ▸ cyc_mem _
  obtain ⟨T,r,hr⟩ := M.expr hm
  obtain ⟨h,hχ,hw⟩ := C.wild (insert 1 T)
  obtain ⟨k,hk,hs⟩ := hw 1 (Finset.mem_insert_self _ _)
  have hpk : M.p h = 1 := by
    have e : h = k.val := by simpa using hk
    rw [e, M.p_K, hs, Units.val_one]
  have ep : (M.twist C).p h = (M.twist C).p 1 := by
    rw [hr, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl ?_
    intro a ha
    obtain ⟨j,hj,hj'⟩ := hw a (Finset.mem_insert_of_mem ha)
    have hh : h * a = a * j.val := by rw [← hj]; group
    simp only [Pi.smul_apply, R, one_mul, hh]
    rw [M.p_type, hj', Units.val_one, one_mul]
  rw [M.twist_p, hχ, hpk, (M.twist C).p_one] at ep
  norm_num at ep

lemma twist_flips (C : M.Char) {N : Subgroup G} (h : M.Flips N)
    (hc : ∀ n : N, C.χ n.val = 1) : (M.twist C).Flips N := by
  intro y
  obtain ⟨n,k,he,hs⟩ := h y
  have e := congrArg C.χ he
  rw [map_mul, map_mul, hc, one_mul] at e
  have hk : C.χ k.val = 1 := mul_left_cancel (e.symm.trans (mul_one _).symm)
  refine ⟨n,k,he,?_⟩
  change ((C.χ k.val * M.s k : ℂˣ) : ℂ) = -1
  rwa [hk, one_mul]

lemma hecke_twist (C : M.Char) {H : Type} [Group H] {U : Subgroup H} {ι : H →* G}
    (hg : M.Good U ι) (hχ : ∀ h, C.χ (ι h) = 1) :
    (∀ h ∈ U, R (ι h) M.p = M.p ∧ R (ι h) (M.twist C).p = (M.twist C).p) ∧
    ∀ ker : H → ℂ, Bi U ker → Set.Finite { z : H ⧸ U | ker (Quotient.out z) ≠ 0 } →
      ∃ c : ℂ, (∀ g : G, heck U ι ker M.p g = c * M.p g) ∧
        (∀ g : G, heck U ι ker (M.twist C).p g = c * (M.twist C).p g) := by
  constructor
  · intro h hh
    refine ⟨M.fixed hg h hh,?_⟩
    ext g
    have e : M.p (g * ι h) = M.p g := congrFun (M.fixed hg h hh) g
    simp only [R, M.twist_p, map_mul, hχ, mul_one, e]
  · intro ker hb _
    obtain ⟨c,hc⟩ := M.hecke_eigen hg hb
    refine ⟨c,hc,fun g => ?_⟩
    rw [M.twist_p, mul_left_comm, ← hc g]
    unfold heck
    rw [← tsum_mul_left]
    apply tsum_congr
    intro z
    simp only [M.twist_p, map_mul, hχ, mul_one, mul_left_comm]

end AT2.Model
end

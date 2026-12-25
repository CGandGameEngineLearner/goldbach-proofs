import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T02Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T05Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T06Tensor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.CompleteSublattice

section

section
namespace Conjectures.Bsd.ShaAvTensorV1.SF
open Conjectures.Bsd.ShaAvTensorV1.AR Filter Topology MeasureTheory

lemma frequently_nhdsLE_of_ae {P : ℝ → Prop} (h : ∀ᵐ t, P t) (a) :
    ∃ᶠ t in 𝓝[≤] a, P t := by
  intro hn
  obtain ⟨l,hl,hs⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp hn
  simpa only [Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos,
    not_le.mpr hl] using measure_mono_null hs h

variable {X : Type*} [Flags X]

namespace Layered
variable {f g : X → ℝ}

lemma eq (hf : Layered f) (hg : Layered g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) = g (ind (cut x t))) : f x = g x :=
  le_antisymm (hf.le hg ht x (fun t => (h t).le)) (hg.le hf ht.symm x (fun t => (h t).ge))

lemma tight (hf : Layered f) (hg : Layered g) (cf : Continuous f) (cg : Continuous g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t)))
    (k : g x ≤ f x) (a) :
    f (ind (cut x a)) = g (ind (cut x a)) := by
  let u (t : ℝ) := ind (cut x t)
  have e : (fun t => g (u t) - f (u t)) =
      layer (fun U => g (ind U) - f (ind U)) x := by
    ext t; simp only [u, layer, ht, sub_self, ite_self, sub_zero]
  have p := hg.sub hf x
  simp only [← e, le_antisymm (hf.le hg ht x h) k, sub_self] at p
  have q := (integral_eq_zero_iff_of_nonneg (fun t => sub_nonneg.mpr (h t)) p.1).mp p.2
  have c : Tendsto u (𝓝[≤] a) (𝓝 (u a)) := continuous_ind.tendsto' _ _ rfl |>.comp (cut_left x a)
  exact tendsto_nhds_unique_of_frequently_eq ((cf.tendsto _).comp c) ((cg.tendsto _).comp c)
    (frequently_nhdsLE_of_ae (q.mono fun _ eq => (sub_eq_zero.mp eq).symm) a)

lemma mul_const (hf : Layered f) (c : ℝ) : Layered (fun x => f x * c) := by
  simpa only [mul_comm _ c] using hf.const_mul c

end Layered

lemma pair_eq_prod (hr : rate X = 1) (x y : X)
    (h : ∀ t, pair (ind (cut x t)) y = len (cut x t) * len y) :
    pair x y = len x * len y :=
  (Layered.pair_left y).eq (Layered.len.mul_const (len y))
    (by simp [ind_top, pair_comm _ y, pair_anchor, len_anchor, hr]) x (by simpa only [len_ind])

lemma pair_eq_prod₂ (hr : rate X = 1) (x y : X)
    (h : ∀ s t, len (cut x s ⊓ cut y t) = len (cut x s) * len (cut y t)) :
    pair x y = len x * len y := by
  refine pair_eq_prod hr x y (fun s => ?_)
  rw [pair_comm, mul_comm, ← len_ind]
  exact pair_eq_prod hr _ _ fun t => by rw [pair_ind, len_ind, inf_comm, h, mul_comm]

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

namespace Reg
variable {α β : Type*} (r : Reg α)

theorem eq_iff {x y : TapeBits} : r x = r y ↔ Agree r.bits x y :=
  ⟨fun e i hi => congrFun (r.code.injective e) ⟨i, hi⟩, fun h => r.dep h⟩

def put (w : TapeBits) (a : α) : TapeBits :=
  fun i => if h : i ∈ r.bits then r.code.symm a ⟨i,h⟩ else w i

theorem put_apply (w : TapeBits) (a : α) : r (r.put w a) = a := by
  apply r.code.eq_symm_apply.mp
  funext i
  exact dite_eq_left i.property

theorem put_out (w : TapeBits) (a : α) {i : ℕ} (hi : i ∉ r.bits) : r.put w a i = w i :=
  dite_eq_right hi

theorem eq_of_eq_and_out {x y : TapeBits} (e : r x = r y)
    (out : ∀ i ∉ r.bits, x i = y i) : x = y := by
  funext i
  by_cases hi : i ∈ r.bits
  · exact r.eq_iff.mp e i hi
  · exact out i hi

theorem put_self (w : TapeBits) : r.put w (r w) = w :=
  r.eq_of_eq_and_out (r.put_apply ..) (fun _ h => r.put_out _ _ h)

theorem put_put (w : TapeBits) (a b : α) :
    r.put (r.put w a) b = r.put w b := by
  apply r.eq_of_eq_and_out (by simp [put_apply])
  intro i hi
  simp [put_out, hi]

theorem put_disjoint {s : Reg β} (h : Disjoint r.bits s.bits) (w : TapeBits) (b : β) :
    r (s.put w b) = r w :=
  r.dep (fun _ hi => s.put_out _ _ (Finset.disjoint_left.mp h hi))

theorem surjective : Function.Surjective r :=
  fun a => ⟨_, r.put_apply (fun _ => false) a⟩

include r in
theorem finite : Finite α := Finite.of_equiv _ r.code

theorem card_eq : Nat.card α = 2 ^ r.bits.card := by
  rw [← Nat.card_congr r.code, Nat.card_fun]
  simp

theorem isLocal : Local r := ⟨_, r.dep⟩

theorem bits_subset {I : Set ℕ} (h : DependsOn r I) : ↑r.bits ⊆ I := by
  classical
  let x : TapeBits := fun _ => false
  let y : TapeBits := fun i => if i ∈ I then false else true
  have h' : r x = r y := h (fun _ hi => (ite_eq_left hi).symm)
  intro i hi
  simpa [x, y] using (r.eq_iff.mp h' i hi).symm

theorem ext {r s : Reg α} (h : ∀ w, r w = s w) : r = s := by
  have hb : r.bits = s.bits := Finset.coe_injective (Set.Subset.antisymm
    (r.bits_subset (funext h ▸ s.dep))
    (s.bits_subset ((funext h).symm ▸ r.dep)))
  obtain ⟨b, c⟩ := r
  obtain ⟨d, k⟩ := s
  change b = d at hb
  subst d
  congr
  apply Equiv.ext; intro x
  have e : (fun i : b => truncBits x i) = x := funext fun i => dite_eq_left i.property
  rw [← e]
  exact h _

theorem based (f : α → α) : Based (fun w => r.put w (f (r w))) r.bits where
  out w _ hi := r.put_out w _ hi
  agree x y h := r.eq_iff.mp (by rw [put_apply, put_apply, r.eq_iff.mpr h])

def gate : Equiv.Perm α →* Gate where
  toFun g :=
    { perm :=
        { toFun := fun w => r.put w (g (r w))
          invFun := fun w => r.put w (g.symm (r w))
          left_inv := fun w => by simp [put_apply, put_put, put_self]
          right_inv := fun w => by simp [put_apply, put_put, put_self] }
      finite := ⟨_, r.based g⟩ }
  map_one' := Gate.ext fun w => r.put_self w
  map_mul' g h := Gate.ext fun w => by
    change _ = r.put (r.put w (h (r w))) (g (r (r.put w (h (r w)))))
    rw [put_put, put_apply]
    rfl

theorem gate_eq (g : Equiv.Perm α) (w : TapeBits) : r.gate g w = r.put w (g (r w)) := rfl

theorem gate_on (g : Equiv.Perm α) : (r.gate g).On r.bits := r.based g

theorem gate_apply (g : Equiv.Perm α) (w : TapeBits) : r (r.gate g w) = g (r w) :=
  r.put_apply ..

theorem gate_inv_apply (g : Equiv.Perm α) (w : TapeBits) :
    r ((r.gate g)⁻¹ w) = g⁻¹ (r w) := r.put_apply ..

def raw (I : Finset ℕ) : Reg (I → Bool) := ⟨I, Equiv.refl _⟩

theorem raw_bits (I : Finset ℕ) : (raw I).bits = I := rfl

theorem raw_apply (I : Finset ℕ) (w : TapeBits) :
    raw I w = (fun i : I => w i) := rfl

def relabel (e : α ≃ β) : Reg β := ⟨r.bits, r.code.trans e⟩

theorem relabel_bits (e : α ≃ β) : (r.relabel e).bits = r.bits := rfl

theorem relabel_apply (e : α ≃ β) (w : TapeBits) : r.relabel e w = e (r w) := rfl

def bit (i : ℕ) : Reg Bool := (raw {i}).relabel (Equiv.funUnique _ _)

theorem bit_bits (i : ℕ) : (bit i).bits = {i} := rfl

theorem bit_apply (i : ℕ) (w : TapeBits) : bit i w = w i := rfl

def rename (e : ℕ ↪ ℕ) : Reg α :=
  let f : r.bits ≃ (r.bits.map e : Finset ℕ) :=
    (Equiv.Set.image _ _ e.injective).trans (Set.equivOfEq (Finset.coe_map ..).symm)
  ⟨_, (Equiv.arrowCongr f.symm (Equiv.refl Bool)).trans r.code⟩

theorem rename_bits (e : ℕ ↪ ℕ) : (r.rename e).bits = r.bits.map e := rfl

theorem rename_apply (e : ℕ ↪ ℕ) (w : TapeBits) :
    r.rename e w = r (w ∘ e) := rfl

variable (s : Reg β)

def prod (h : Disjoint r.bits s.bits) : Reg (α × β) :=
  let f : (r.bits ∪ s.bits : Finset ℕ) ≃ (r.bits ⊕ s.bits) :=
    (Set.equivOfEq (Finset.coe_union ..)).trans (Equiv.Set.union (Finset.disjoint_coe.mpr h))
  ⟨_, (Equiv.arrowCongr f (Equiv.refl Bool)).trans <|
      (Equiv.sumArrowEquivProdArrow ..).trans <|
      Equiv.prodCongr r.code s.code⟩

theorem prod_bits (h : Disjoint r.bits s.bits) :
    (r.prod s h).bits = r.bits ∪ s.bits := rfl

theorem prod_apply (h : Disjoint r.bits s.bits) (w : TapeBits) :
    r.prod s h w = (r w, s w) := rfl

theorem prod_put (h : Disjoint r.bits s.bits) (w : TapeBits) (a : α × β) :
    (r.prod s h).put w a = r.put (s.put w a.2) a.1 := by
  apply (r.prod s h).eq_of_eq_and_out
  · rw [put_apply, prod_apply, put_apply, s.put_disjoint h.symm, put_apply]
  · intro i hi; rw [put_out _ _ _ hi]
    simp only [prod_bits, Finset.mem_union, not_or] at hi
    rw [put_out _ _ _ hi.1, put_out _ _ _ hi.2]

section
variable {ι : Type*} [Fintype ι] {γ : ι → Type*} (q : ∀ i, Reg (γ i))
  (h : Pairwise (fun i j => Disjoint (q i).bits (q j).bits))

include h in
def pi : Reg (∀ i, γ i) :=
  let f : ((i : ι) × (q i).bits) ≃ ↥(Finset.univ.biUnion fun i => (q i).bits) :=
    Equiv.ofBijective (fun p => ⟨p.2, Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, p.2.prop⟩⟩) <| by
      constructor
      · rintro ⟨i, x⟩ ⟨j, y⟩ e
        have e' : x.val = y.val := by exact (congrArg Subtype.val e)
        have hij : i = j := by
          by_contra ne
          exact (Finset.disjoint_left.mp (h ne) x.prop) (e'.symm ▸ y.prop)
        subst j
        cases Subtype.ext e'
        rfl
      · rintro ⟨z, hz⟩
        obtain ⟨i,-,hi⟩ := Finset.mem_biUnion.mp hz
        exact ⟨⟨i, z, hi⟩, rfl⟩
  ⟨_, (Equiv.arrowCongr f.symm (Equiv.refl Bool)).trans <|
      (Equiv.piCurry _).trans <|
      Equiv.piCongrRight (fun i => (q i).code)⟩

theorem pi_bits : (pi q h).bits = Finset.univ.biUnion fun i => (q i).bits := rfl

theorem pi_apply (w : TapeBits) : pi q h w = (fun i => q i w) := rfl

end

theorem exists_bits (I : Finset ℕ) (h : Nat.card α = 2 ^ I.card) :
    ∃ r : Reg α, r.bits = I := by
  have : 0 < Nat.card α := h.symm ▸ Nat.two_pow_pos _
  have := (Nat.card_pos_iff.mp this).2
  obtain ⟨e⟩ := Finite.card_eq.mp ((raw I).card_eq.trans h.symm)
  exact ⟨⟨I,e⟩,rfl⟩

theorem exists_subset {n : ℕ} (h : Nat.card α = 2 ^ n) {I : Set ℕ} (hI : I.Infinite) :
    ∃ r : Reg α, ↑r.bits ⊆ I := by
  obtain ⟨J, sub, rfl⟩ := hI.exists_subset_card_eq n
  obtain ⟨r,rfl⟩ := exists_bits J h
  exact ⟨r, sub⟩

theorem exists_disjoint {n : ℕ} (h : Nat.card α = 2 ^ n) (I : Finset ℕ) :
    ∃ r : Reg α, Disjoint r.bits I := by
  obtain ⟨r, hr⟩ := exists_subset h I.finite_toSet.infinite_compl
  exact ⟨r, Finset.disjoint_left.mpr (fun _ hi => hr hi)⟩

end Reg
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Conjectures.Bsd.ShaAvTensorV1.AR MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S T : Finset ℕ}

lemma varianceBits_nonneg (a : Vec) : 0 ≤ varianceBits a :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma varianceBits_zero : varianceBits 0 = 0 := by simp [varianceBits]

lemma varianceBits_eq {a : Vec} (h : a.support ⊆ S) :
    varianceBits a = Real.log 2 * ∑ i ∈ S, (a i) ^ 2 :=
  congrArg _ (Finset.sum_subset h fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

lemma varianceBits_smul (s : ℝ) (a : Vec) :
    varianceBits (s • a) = s ^ 2 * varianceBits a := by
  rw [varianceBits_eq Finsupp.support_smul, varianceBits]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_left_comm ..

lemma varianceBits_rename (a : Vec) (e : ℕ ↪ ℕ) :
    varianceBits (a.embDomain e) = varianceBits a := by
  simp [varianceBits]

lemma ones_apply (S : Finset ℕ) (i : ℕ) :
    ones S i = if i ∈ S then 1 else 0 := by
  simp [ones, Finsupp.single_apply]

lemma support_ones (S : Finset ℕ) : (ones S).support = S := by
  ext; simp [ones_apply]

lemma ones_empty : ones ∅ = 0 := by simp [ones]

lemma ones_singleton (i : ℕ) : ones {i} = Finsupp.single i 1 := by simp [ones]

lemma ones_union (h : Disjoint S T) : ones (S ∪ T) = ones S + ones T :=
  Finset.sum_union h

lemma embDomain_ones (S : Finset ℕ) (e : ℕ ↪ ℕ) :
    (ones S).embDomain e = ones (S.map e) := by
  induction S using Finset.induction_on with
  | empty => simp [ones_empty]
  | @insert i S hi ih =>
    unfold ones at ih ⊢
    rw [Finset.map_insert, Finset.sum_insert hi, Finsupp.embDomain_add, ih,
      Finsupp.embDomain_single, Finset.sum_insert (by simpa)]

lemma varianceBits_ones (S : Finset ℕ) :
    varianceBits (ones S) = S.card * Real.log 2 := by
  simp [varianceBits, ones_apply, support_ones, mul_comm]

lemma Reg.variance {α : Type*} (q : Reg α) :
    varianceBits (ones q.bits) = Real.log (Nat.card α) := by
  rw [varianceBits_ones,
    q.card_eq,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)
variable {a b : Vec}

lemma len_dial (a : Vec) : len (m.dial a) = 0 := by
  rw [← sub_zero (len _), ← len_zero (X := X), ← displ_mean, m.dial_law,
    integral_smul_measure, integral_id_gaussianReal, smul_zero, len_zero]

lemma size_dial_sq (a : Vec) :
    size (m.dial a) ^ 2 = rate X * varianceBits a := by
  simpa only [sub_zero, m.dial_zero, size] using m.dial_dist_sq a 0

lemma pair_dial (ha : a.support ⊆ S) (hb : b.support ⊆ S) :
    pair (m.dial a) (m.dial b) =
      rate X * Real.log 2 * ∑ i ∈ S, a i * b i := by
  rw [pair, m.size_dial_sq, m.size_dial_sq, m.dial_dist_sq,
    varianceBits_eq ha, varianceBits_eq hb,
    varianceBits_eq (Finsupp.support_sub.trans (Finset.union_subset ha hb))]
  simp only [Finsupp.sub_apply, sub_sq, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma pair_dial_add (a b c : Vec) :
    pair (m.dial (a + b)) (m.dial c) =
      pair (m.dial a) (m.dial c) + pair (m.dial b) (m.dial c) := by
  let S := a.support ∪ b.support ∪ c.support
  have hc : c.support ⊆ S := Finset.subset_union_right
  rw [m.pair_dial (Finsupp.support_add.trans Finset.subset_union_left) hc,
    m.pair_dial (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    m.pair_dial (Finset.subset_union_right.trans Finset.subset_union_left) hc]
  simp [add_mul, Finset.sum_add_distrib, mul_add]

lemma pair_dial_smul (s : ℝ) (a b : Vec) :
    pair (m.dial (s • a)) (m.dial b) = s * pair (m.dial a) (m.dial b) := by
  rw [m.pair_dial (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    m.pair_dial Finset.subset_union_left Finset.subset_union_right]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc s, ← Finset.mul_sum]
  ring

lemma dial_add (a b : Vec) : m.dial (a + b) = cadd (m.dial a) (m.dial b) := by
  have left : pair (m.dial a) (m.dial (a + b)) =
      size (m.dial a) ^ 2 + pair (m.dial a) (m.dial b) := by
    rw [pair_comm, m.pair_dial_add, pair_self, pair_comm]
  have right : pair (m.dial b) (m.dial (a + b)) =
      pair (m.dial a) (m.dial b) + size (m.dial b) ^ 2 := by
    rw [pair_comm, m.pair_dial_add, pair_self]
  apply eq_cadd
  rw [← pair_self (m.dial (a+b)), m.pair_dial_add, left, right]
  exact le_of_eq (by ring)

lemma dial_smul {s : ℝ} (hs : 0 ≤ s) (a : Vec) : m.dial (s • a) = dil s (m.dial a) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, pair_dil_right hs, m.pair_dial_smul, pair_self, size_dil hs,
    mul_pow, m.size_dial_sq, m.size_dial_sq, varianceBits_smul]
  ring

lemma pair_dial_of_disjoint (h : Disjoint a.support b.support) :
    pair (m.dial a) (m.dial b) = 0 := by
  rw [m.pair_dial Finset.subset_union_left Finset.subset_union_right]
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  by_cases hi : i ∈ a.support
  · exact mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hi))
  · exact mul_eq_zero_of_left (Finsupp.notMem_support_iff.mp hi) _

lemma flat_dial : ConeFlat (Set.range m.dial) where
  zero_mem := ⟨0, m.dial_zero⟩
  dil_mem := by
    rintro _ ⟨a,rfl⟩ t
    rcases le_total t 0 with h | h
    · rw [dil_nonpos h]; exact ⟨0, m.dial_zero⟩
    · exact ⟨_, m.dial_smul h a⟩
  cadd_mem := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_, m.dial_add a b⟩
  linear := by
    rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩; rw [← m.dial_add, m.pair_dial_add]

lemma len_eval (z : Chamber) : len (m.eval z) = 0 := by simp [eval, len_gateAct, len_dial]

lemma size_eval_sq (z : Chamber) : size (m.eval z) ^ 2 = rate X * varianceBits z.vec := by
  rw [eval, size_gateAct, m.size_dial_sq]

lemma law_eval (z : Chamber) : displ 0 (m.eval z) =
    ENNReal.ofReal (rate X) • gaussianReal 0 (varianceBits z.vec).toNNReal := by
  rw [eval, marginal_gateAct, m.dial_law]

lemma eval_one (a : Vec) : m.eval ⟨1,a⟩ = m.dial a :=
  gateAct_one ..

lemma eval_zero (g : Gate) : m.eval ⟨g,0⟩ = 0 := by
  change m.act g (m.dial 0) = _
  rw [m.dial_zero, act, gateAct_zero]

lemma act_eval (g : Gate) (z : Chamber) :
    m.act g (m.eval z) = m.eval ⟨g * z.gate, z.vec⟩ :=
  (gateAct_mul ..).symm

lemma dil_eval {s : ℝ} (hs : 0 ≤ s) (z : Chamber) :
    dil s (m.eval z) = m.eval ⟨z.gate, s • z.vec⟩ := by
  simp only [eval, m.dial_smul hs, act, gateAct_dil]

end Meter
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Set

variable {α β : Type*} {r : TapeBits → α} {s : TapeBits → β}
variable {I J : Set ℕ}

theorem dependsOn_map (h : DependsOn r I) (f : α → β) :
    DependsOn (fun x => f (r x)) I := fun _ _ e => congrArg f (h e)

theorem dependsOn_prod (h : DependsOn r I) (k : DependsOn s I) :
    DependsOn (fun x => (r x, s x)) I := fun _ _ e => Prod.ext (h e) (k e)

theorem dependsOn_rename (h : DependsOn r I) (f : ℕ → ℕ) :
    DependsOn (fun x => r (x ∘ f)) (f '' I) :=
  fun _ _ e => h (fun i hi => e _ ⟨i, hi, rfl⟩)

theorem dependsOn_inter (h : DependsOn r I) (k : DependsOn r J) :
    DependsOn r (I ∩ J) := by
  classical
  intro x y e
  let z : TapeBits := fun i => if i ∈ I then x i else y i
  have zx : r z = r x := h fun _ hi => ite_eq_left hi
  refine zx.symm.trans (k fun i hi => ?_)
  by_cases hi' : i ∈ I
  · exact (ite_eq_left hi').trans (e i ⟨hi',hi⟩)
  · exact ite_eq_right hi'

lemma Based.inter {f : TapeBits → TapeBits} (h : Based f I) (k : Based f J) :
    Based f (I ∩ J) where
  out w i hi := by
    by_cases hi' : i ∈ I
    · exact k.out w (fun hj => hi ⟨hi',hj⟩)
    · exact h.out w hi'
  agree _ _ e i hi := dependsOn_inter (r := fun x => f x i)
    (fun _ _ e' => h.agree e' i hi.1) (fun _ _ e' => k.agree e' i hi.2) e

theorem exists_min_bits {P : Set ℕ → Prop} (h : ∃ B : Finset ℕ, P B)
    (inter : ∀ ⦃I J⦄, P I → P J → P (I ∩ J)) :
    ∃ B : Finset ℕ, P B ∧ ∀ I, P I → ↑B ⊆ I := by
  classical
  obtain ⟨B, hB, hmin⟩ := WellFounded.has_min wellFounded_lt
    {B : Finset ℕ | P B} h
  refine ⟨B, hB, fun I hI => ?_⟩
  let J := ((B : Set ℕ) ∩ I)
  have fin : J.Finite := B.finite_toSet.inter_of_left I
  have hj : P fin.toFinset := by rw [fin.coe_toFinset]; exact inter hB hI
  have eq : fin.toFinset = B := by
    have sub : fin.toFinset ≤ B := fun _ hi => (fin.mem_toFinset.mp hi).1
    exact sub.eq_or_lt.resolve_right (hmin _ hj)
  exact fun i hi => (fin.mem_toFinset.mp (by rwa [eq])).2

namespace Local

theorem minimal (h : Local r) :
    ∃ B : Finset ℕ, DependsOn r B ∧ ∀ I, DependsOn r I → ↑B ⊆ I :=
  exists_min_bits h fun _ _ => dependsOn_inter

theorem shrink (h : Local r) (k : DependsOn r I) :
    ∃ B : Finset ℕ, DependsOn r B ∧ ↑B ⊆ I := by
  obtain ⟨B, hB, hmin⟩ := h.minimal
  exact ⟨B,hB,hmin I k⟩

theorem const (a : α) : Local (fun _ => a) := ⟨∅, fun _ _ _ => rfl⟩

theorem map (h : Local r) (f : α → β) : Local (fun x => f (r x)) := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, dependsOn_map h f⟩

theorem prod (h : Local r) (k : Local s) : Local (fun x => (r x, s x)) := by
  obtain ⟨I,h⟩ := h
  obtain ⟨J,k⟩ := k
  refine ⟨I ∪ J, ?_⟩
  rw [Finset.coe_union]
  exact dependsOn_prod (h.mono subset_union_left) (k.mono subset_union_right)

theorem rename (h : Local r) (f : ℕ → ℕ) : Local (fun x => r (x ∘ f)) := by
  obtain ⟨I,h⟩ := h
  exact ⟨I.image f, by rw [Finset.coe_image]; exact dependsOn_rename h _⟩

theorem pi [Finite α] {γ : α → Type*} {f : ∀ i, TapeBits → γ i} (h : ∀ i, Local (f i)) :
    Local (fun x i => f i x) := by
  have := Fintype.ofFinite α
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun _ _ e => funext fun i =>
    hI i fun j hj => e j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,hj⟩)⟩

theorem gate (h : Local r) (g : Gate) : Local (fun x => r (g x)) := by
  obtain ⟨I,h⟩ := h
  obtain ⟨J,k⟩ := g.finite
  refine ⟨I ∪ J, ?_⟩
  rw [Finset.coe_union]
  exact fun _ _ e => h.mono subset_union_left ((k.mono subset_union_right).agree e)

end Local

theorem dependsOn_gate {g : Gate} (h : DependsOn r I) (k : g.On I) :
    DependsOn (fun x => r (g x)) I :=
  fun _ _ e => h (k.agree e)

lemma Based.disjoint {f : TapeBits → TapeBits} (h : Based f I) (k : Disjoint I J)
    (x : TapeBits) : Agree J (f x) x :=
  fun _ hi => h.out x (fun e => disjoint_left.mp k e hi)

theorem dependsOn_gate_eq {g : Gate} (h : DependsOn r I) (k : g.On J)
    (d : Disjoint I J) (x : TapeBits) : r (g x) = r x :=
  h (k.disjoint d.symm x)

namespace Gate

theorem minimal (g : Gate) :
    ∃ B : Finset ℕ, g.On B ∧ ∀ I, g.On I → ↑B ⊆ I :=
  exists_min_bits g.finite fun _ _ => Based.inter

def bits (g : Gate) := g.minimal.choose

lemma on_bits (g : Gate) : g.On g.bits := g.minimal.choose_spec.1

lemma on_iff (g : Gate) : g.On I ↔ (g.bits : Set ℕ) ⊆ I :=
  ⟨g.minimal.choose_spec.2 I, g.on_bits.mono⟩

lemma On.mono {g : Gate} (h : g.On I) (k : I ⊆ J) : g.On J := Based.mono h k

lemma On.commute {g h : Gate} (a : g.On I) (b : h.On J) (d : Disjoint I J) :
    Commute g h := by
  refine ext fun x => ?_
  funext i
  rw [mul_apply, mul_apply]
  by_cases hi : i ∈ I
  · exact (a.agree (b.disjoint d.symm x) i hi).trans (b.disjoint d.symm _ i hi).symm
  · rw [a.out _ hi]
    by_cases hj : i ∈ J
    · exact (b.agree (a.disjoint d x) i hj).symm
    · rw [b.out _ hj, b.out _ hj, a.out _ hi]

end Gate

namespace Reg

variable (q : Reg α) {g : Gate}

lemma factor {f : TapeBits → β} (h : DependsOn f q.bits) : ∃ F : α → β, f = F ∘ q :=
  ⟨fun a => f (q.put default a), funext fun _ => h (q.eq_iff.mp (q.put_apply ..).symm)⟩

theorem gate_injective : Function.Injective q.gate := by
  intro p p' e
  refine Equiv.ext fun a => ?_
  obtain ⟨x,rfl⟩ := q.surjective a
  rw [← gate_apply, ← gate_apply, e]

lemma exists_gate (h : g.On q.bits) : ∃ p, q.gate p = g := by
  obtain ⟨f,e⟩ := q.factor (dependsOn_gate q.dep h)
  have onto := q.surjective.comp g.perm.surjective
  change Function.Surjective (fun x => q (g x)) at onto
  rw [e] at onto
  have := q.finite
  let p := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto.of_comp)
  refine ⟨p, Gate.ext fun x => q.eq_of_eq_and_out ?_ ?_⟩
  · rw [gate_apply]; exact (congrFun e x).symm
  · intro i hi; rw [(q.gate_on p).out _ hi, h.out _ hi]

def lower (h : g.On q.bits) : Equiv.Perm α := (q.exists_gate h).choose

lemma gate_lower (h : g.On q.bits) : q.gate (q.lower h) = g :=
  (q.exists_gate h).choose_spec

lemma lower_apply (h : g.On q.bits) (x : TapeBits) : q.lower h (q x) = q (g x) := by
  rw [← gate_apply, gate_lower]

end Reg

instance gate_finite (B : Finset ℕ) : Finite {g : Gate // g.On B} := by
  refine Finite.of_injective (fun g => (Reg.raw B).lower g.prop) fun x y e => ?_
  apply Subtype.ext
  exact ((Reg.raw B).gate_lower x.prop).symm.trans
    ((congrArg (Reg.raw B).gate e).trans ((Reg.raw B).gate_lower y.prop))

instance : Countable Gate := by
  refine Function.Surjective.countable (f := fun p : (B : Finset ℕ) × {g : Gate // g.On B} =>
    (p.2 : Gate)) ?_
  intro g
  obtain ⟨B,h⟩ := g.finite
  exact ⟨⟨B, g, h⟩, rfl⟩

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Set Function

namespace Gate

variable (e : ℕ ↪ ℕ)

def renameFn (g : Gate) (w : TapeBits) : TapeBits :=
  extend e (g (w ∘ e)) w

lemma renameFn_eval (g : Gate) (w : TapeBits) (i : ℕ) :
    renameFn e g w (e i) = g (w ∘ e) i :=
  e.injective.extend_apply ..

lemma renameFn_out (g : Gate) (w : TapeBits) {i} (h : i ∉ range e) :
    renameFn e g w i = w i :=
  extend_apply' _ _ _ h

lemma renameFn_one (w : TapeBits) : renameFn e 1 w = w := by
  funext i
  by_cases h : i ∈ range e
  · obtain ⟨j,rfl⟩ := h; rw [renameFn_eval]; rfl
  · exact renameFn_out _ _ _ h

lemma renameFn_mul (g h : Gate) (w : TapeBits) :
    renameFn e (g * h) w = renameFn e g (renameFn e h w) := by
  funext i
  by_cases hi : i ∈ range e
  · obtain ⟨j,rfl⟩ := hi
    rw [renameFn_eval, renameFn_eval, mul_apply, show renameFn e h w ∘ e = h (w ∘ e) from
      funext (renameFn_eval e h w)]
  · rw [renameFn_out _ _ _ hi, renameFn_out _ _ _ hi, renameFn_out _ _ _ hi]

lemma based_renameFn {g : Gate} {I} (h : g.On I) : Based (renameFn e g) (e '' I) where
  out w i hi := by
    by_cases him : i ∈ range e
    · obtain ⟨j,rfl⟩ := him
      rw [renameFn_eval]
      exact h.out _ fun hj => hi ⟨j,hj,rfl⟩
    · exact renameFn_out _ _ _ him
  agree x y a := by
    rintro _ ⟨i,hi,rfl⟩
    rw [renameFn_eval, renameFn_eval]
    exact h.agree (fun j hj => a _ ⟨j,hj,rfl⟩) _ hi

def rename : Gate →* Gate where
  toFun g := {
    perm := {
      toFun := renameFn e g
      invFun := renameFn e g⁻¹
      left_inv w := by rw [← renameFn_mul, inv_mul_cancel, renameFn_one]
      right_inv w := by rw [← renameFn_mul, mul_inv_cancel, renameFn_one] }
    finite := by
      obtain ⟨I,h⟩ := g.finite
      refine ⟨I.map e, ?_⟩
      rw [Finset.coe_map]
      exact based_renameFn e h }
  map_one' := ext (renameFn_one e)
  map_mul' g h := ext (renameFn_mul e g h)

lemma rename_eval (g : Gate) (w : TapeBits) (i : ℕ) :
    rename e g w (e i) = g (w ∘ e) i := renameFn_eval ..

lemma rename_out (g : Gate) (w : TapeBits) {i} (h : i ∉ range e) :
    rename e g w i = w i := renameFn_out _ _ _ h

lemma On.rename {g : Gate} {I} (h : g.On I) :
    (rename e g).On (e '' I) := based_renameFn e h

end Gate

namespace Chamber

variable (e : ℕ ↪ ℕ)

def rename (z : Chamber) : Chamber :=
  ⟨Gate.rename e z.gate, z.vec.embDomain e⟩

lemma gate_rename (z : Chamber) : (z.rename e).gate = Gate.rename e z.gate := rfl
lemma vec_rename (z : Chamber) : (z.rename e).vec = z.vec.embDomain e := rfl

lemma On.mono {z : Chamber} {I J} (h : z.On I) (le : I ⊆ J) : z.On J :=
  ⟨h.gate.mono le, h.support.trans le⟩

lemma On.rename {z : Chamber} {I} (h : z.On I) :
    (z.rename e).On (e '' I) where
  gate := h.gate.rename e
  support := by simpa [vec_rename] using image_mono (f := e) h.support

lemma on_univ (z : Chamber) : z.On univ := by
  obtain ⟨I,h⟩ := z.gate.finite
  exact ⟨h.mono (subset_univ _), subset_univ _⟩

lemma rename_range (z : Chamber) : (z.rename e).On (range e) := by
  simpa using z.on_univ.rename e

end Chamber

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Set

variable {I J : Set ℕ} {e f : ℕ ↪ ℕ}

namespace Based

lemma agree_iff {g : Equiv.Perm TapeBits} (h : Based g I) (x y : TapeBits) :
    Agree I x y ↔ Agree I (g x) (g y) :=
  ⟨fun e => h.agree e, fun k => by simpa using h.symm.agree k⟩

end Based

namespace Gate

lemma rename_trans (e f : ℕ ↪ ℕ) (g : Gate) :
    rename (e.trans f) g = rename f (rename e g) := by
  refine ext fun x => funext fun k => ?_
  by_cases hf : k ∈ range f
  · obtain ⟨j,rfl⟩ := hf
    rw [rename_eval]
    by_cases he : j ∈ range e
    · obtain ⟨i,rfl⟩ := he
      rw [rename_eval e]
      exact rename_eval (e.trans f) _ _ _
    · rw [rename_out e _ _ he]
      exact rename_out _ _ _ fun ⟨i,hi⟩ => he ⟨i,f.injective hi⟩
  · rw [rename_out f _ _ hf]
    exact rename_out _ _ _ fun ⟨i,hi⟩ => hf ⟨_,hi⟩

lemma rename_refl (g : Gate) : rename (.refl ℕ) g = g :=
  ext fun x => funext fun i => rename_eval (.refl ℕ) g x i

lemma On.rename_congr {g : Gate} (h : g.On I) (ef : EqOn e f I) :
    Gate.rename e g = Gate.rename f g := by
  refine ext fun x => funext fun j => ?_
  by_cases hj : j ∈ e '' I
  · obtain ⟨i,hi,rfl⟩ := hj
    rw [rename_eval, ef hi, rename_eval]
    exact h.agree (fun _ hk => congrArg x (ef hk)) _ hi
  · rw [(h.rename e).out _ hj, (h.rename f).out]
    rwa [← ef.image_eq]

def Addr (g : Gate) (p : Equiv.Perm ℕ) : Prop :=
  ∀ x i, g x (p i) = x i

lemma Addr.mul_eq {g : Gate} {p : Equiv.Perm ℕ} (a : g.Addr p) (h : Gate) :
    g * h = rename p.toEmbedding h * g := by
  refine ext fun x => funext fun j => ?_
  obtain ⟨i,rfl⟩ := (show Function.Surjective p.toEmbedding from p.surjective) j
  rw [mul_apply, mul_apply, rename_eval,
    show g x ∘ p.toEmbedding = x from funext (a x)]
  exact a _ _

lemma exists_addr (p : Equiv.Perm ℕ) (h : ∀ i ∉ I, p i = i) (fin : I.Finite) :
    ∃ g : Gate, g.On I ∧ g.Addr p := by
  let t := Equiv.arrowCongr p (Equiv.refl Bool)
  have ht : Based t I := {
    out := fun x i hi => congrArg x (p.symm_apply_eq.mpr (h i hi).symm)
    agree := fun {_ _} e i hi => e (p.symm i) (by
      by_contra hn
      have eq := h _ hn
      rw [p.apply_symm_apply] at eq
      exact hn (eq ▸ hi))
  }

  exact ⟨⟨t, fin.toFinset, by rwa [fin.coe_toFinset]⟩, ht,
    fun x i => congrArg x (p.symm_apply_apply i)⟩

lemma exists_addr_between (e f : ℕ ↪ ℕ) (fin : I.Finite) :
    ∃ g : Gate, g.On (e '' I ∪ f '' I) ∧
      ∃ p : Equiv.Perm ℕ, g.Addr p ∧ ∀ i ∈ I, p (e i) = f i := by
  classical
  let S := e '' I ∪ f '' I
  let E : I → S := fun i => ⟨e i,.inl ⟨i,i.property,rfl⟩⟩
  let F : I → S := fun i => ⟨f i,.inr ⟨i,i.property,rfl⟩⟩
  have := fin.fintype
  obtain ⟨p,h⟩ := Equiv.Perm.exists_extending_pair E F
    (fun _ _ k => Subtype.ext (e.injective (congrArg Subtype.val k)))
    (fun _ _ k => Subtype.ext (f.injective (congrArg Subtype.val k)))
  obtain ⟨g,on,addr⟩ := exists_addr (I := S) (Equiv.Perm.ofSubtype p)
    (fun _ hi => Equiv.Perm.ofSubtype_apply_of_not_mem p hi)
    ((fin.image e).union (fin.image f))
  refine ⟨g,on,_,addr, fun i hi => ?_⟩
  change Equiv.Perm.ofSubtype p (E ⟨i,hi⟩) = _
  simp [h,F]

end Gate

namespace Chamber

private lemma ch_ext {a b : Chamber} (hg : a.gate = b.gate) (hv : a.vec = b.vec) : a = b := by
  cases a; cases b; cases hg; cases hv; rfl

lemma rename_trans (z : Chamber) (e f : ℕ ↪ ℕ) :
    z.rename (e.trans f) = (z.rename e).rename f :=
  ch_ext (Gate.rename_trans ..) (Finsupp.embDomain_trans_apply ..)

lemma rename_refl (z : Chamber) : z.rename (.refl ℕ) = z :=
  ch_ext (Gate.rename_refl _) (by simp [vec_rename, Finsupp.embDomain_refl])

lemma On.rename_congr {z : Chamber} (h : z.On I) (ef : EqOn e f I) :
    z.rename e = z.rename f := by
  refine ch_ext (h.gate.rename_congr ef) ?_
  simp only [vec_rename, Finsupp.embDomain_eq_mapDomain]
  exact Finsupp.mapDomain_congr (fun _ hi => ef (h.support hi))

lemma On.rename_eq {z : Chamber} (h : z.On I) (he : EqOn e id I) :
    z.rename e = z :=
  (h.rename_congr (f := .refl _) he).trans (rename_refl _)

def bits (z : Chamber) : Finset ℕ := z.gate.bits ∪ z.vec.support

lemma on_iff (z : Chamber) : z.On I ↔ ↑z.bits ⊆ I := by
  rw [bits, Finset.coe_union, union_subset_iff, ← Gate.on_iff]
  exact ⟨fun h => ⟨h.gate,h.support⟩, fun h => ⟨h.1,h.2⟩⟩

lemma on_bits (z : Chamber) : z.On z.bits :=
  z.on_iff.mpr (Subset.refl _)

end Chamber
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Conjectures.Bsd.ShaAvTensorV1.AR Set

variable {I J : Set ℕ}

lemma Gate.Addr.agree {g : Gate} {p : Equiv.Perm ℕ} (h : g.Addr p)
    {I J : Set ℕ} (hIJ : ∀ i, i ∈ I ↔ p i ∈ J) (x y : TapeBits) :
    Agree I x y ↔ Agree J (g x) (g y) := by
  constructor
  · intro e j hj
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [h, h]
    exact e i ((hIJ i).mpr hj)
  · intro e i hi
    rw [← h x i, ← h y i]
    exact e _ ((hIJ i).mp hi)

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)

lemma act_dial_single {g : Gate} {i j : ℕ}
    (pos : ∀ x y, Agree {i} x y ↔ Agree {j} (g x) (g y))
    (neg : ∀ x y, Agree {i}ᶜ x y ↔ Agree {j}ᶜ (g x) (g y)) (t : ℝ) :
    m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single j t) := by
  rcases le_total 0 t with ht|ht
  · have e (k) : Finsupp.single k t = t • ones {k} := by simp [ones_singleton, Finsupp.smul_single]

    rw [e, e, m.dial_smul ht, m.dial_smul ht, act, gateAct_dil,
      m.pos {i} {j} g (by simpa using pos)]
  · have e (k) : Finsupp.single k t = (-t) • -ones {k} := by
      simp [ones_singleton, Finsupp.smul_single]
    rw [e, e, m.dial_smul (neg_nonneg.mpr ht), m.dial_smul (neg_nonneg.mpr ht),
      act, gateAct_dil, m.neg {i} {j} g (by simpa using neg)]

lemma act_dial_emb {g : Gate} (a : Vec) (e : ℕ ↪ ℕ)
    (h : ∀ i ∈ a.support, ∀ t : ℝ,
      m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single (e i) t)) :
    m.act g (m.dial a) = m.dial (a.embDomain e) := by
  have aux (S : Finset ℕ) (hs : S ⊆ a.support) :
      let b := ∑ i ∈ S, Finsupp.single i (a i)
      m.act g (m.dial b) = m.dial (b.embDomain e) := by
    dsimp only
    induction S using Finset.induction_on with
    | empty => simp [m.dial_zero, act, gateAct_zero]
    | @insert i S hi ih =>
      obtain ⟨hi',hs⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert hi, Finsupp.embDomain_add, Finsupp.embDomain_single,
        m.dial_add, m.dial_add]
      rw [← h i hi', ← ih hs]
      exact gateAct_cadd ..
  have eq : ∑ i ∈ a.support, Finsupp.single i (a i) = a := Finsupp.sum_single _
  simpa only [eq] using aux a.support Finset.Subset.rfl

lemma act_addr {g : Gate} {p : Equiv.Perm ℕ} (hg : g.Addr p) (a : Vec) :
    m.act g (m.dial a) = m.dial (a.embDomain p.toEmbedding) := by
  apply m.act_dial_emb
  intro i _ t
  apply m.act_dial_single <;> exact hg.agree (fun _ => by simp)

lemma act_eval_addr {g : Gate} {p : Equiv.Perm ℕ} (hg : g.Addr p) (z : Chamber) :
    m.act g (m.eval z) = m.eval (z.rename p.toEmbedding) := by
  simp only [eval, Chamber.gate_rename, Chamber.vec_rename, ← m.act_addr hg]
  rw [act, ← gateAct_mul, hg.mul_eq, gateAct_mul]

lemma realize_rename (e f : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, g.On (e '' (S : Set ℕ) ∪ f '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S → m.act g (m.eval (z.rename e)) = m.eval (z.rename f) := by
  obtain ⟨g,o,p,a,h⟩ := Gate.exists_addr_between e f S.finite_toSet
  exact ⟨g,o,fun z hz => by
    rw [m.act_eval_addr a, ← Chamber.rename_trans, hz.rename_congr
      (show EqOn (e.trans p.toEmbedding) f S from fun _ hi => h _ hi)]⟩

lemma realize_rename_id (e : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, g.On ((S : Set ℕ) ∪ e '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S → m.act g (m.eval z) = m.eval (z.rename e) := by
  simpa [Chamber.rename_refl] using m.realize_rename (.refl ℕ) e S

lemma act_dial_disjoint {g : Gate} (hg : g.On I) (a : Vec)
    (d : Disjoint I (a.support : Set ℕ)) : m.act g (m.dial a) = m.dial a := by
  have emb := m.act_dial_emb (g := g) a (.refl ℕ)
  rw [Finsupp.embDomain_refl] at emb
  apply emb
  intro i hi t
  change _ = m.dial (Finsupp.single i t)
  have sub : I ⊆ {i}ᶜ := fun j hj h => disjoint_left.mp d hj (mem_singleton_iff.mp h ▸ hi)
  have out := hg.mono sub
  apply m.act_dial_single
  · intro x y
    exact forall₂_congr fun k hk => by
      rw [out.out _ (not_not.mpr hk), out.out _ (not_not.mpr hk)]
  · exact out.agree_iff

lemma act_eval_disjoint {g : Gate} {z : Chamber} (hg : g.On I) (hz : z.On J)
    (d : Disjoint I J) : m.act g (m.eval z) = m.eval z := by
  have h := m.act_dial_disjoint hg z.vec (d.mono_right hz.support)
  rw [eval, act, ← gateAct_mul, (hg.commute hz.gate d).eq, gateAct_mul]
  exact congrArg _ h

variable {m} {x y : X}

lemma Ch.fixed {g : Gate} (h : m.Ch J x) (hg : g.On I) (d : Disjoint I J) :
    m.act g x = x := by
  obtain ⟨_,hz,rfl⟩ := h
  exact m.act_eval_disjoint hg hz d

end Meter

namespace Chamber

def combine (x y : Chamber) : Chamber := ⟨x.gate * y.gate, x.vec + y.vec⟩

lemma On.combine {x y : Chamber} (hx : x.On I) (hy : y.On J) :
    (x.combine y).On (I ∪ J) where
  gate := (hx.gate.mono subset_union_left).mul (hy.gate.mono subset_union_right)
  support := (Finset.coe_subset.mpr Finsupp.support_add).trans
    (by rw [Finset.coe_union]; exact union_subset_union hx.support hy.support)

end Chamber

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)
variable {x y : Chamber}

lemma eval_combine_left (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.act (x.combine y).gate (m.dial x.vec) = m.eval x := by
  change gateAct _ (_ * _) _ = _
  rw [gateAct_mul, eval]
  exact congrArg _ (m.act_dial_disjoint hy.gate x.vec (d.symm.mono_right hx.support))

lemma eval_combine_right (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.act (x.combine y).gate (m.dial y.vec) = m.eval y := by
  change gateAct _ (_ * _) _ = _
  rw [gateAct_mul]
  exact m.act_eval_disjoint hx.gate hy d

lemma eval_combine (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.eval (x.combine y) = cadd (m.eval x) (m.eval y) := by
  rw [← m.eval_combine_left hx hy d, ← m.eval_combine_right hx hy d,
    act, ← gateAct_cadd, ← m.dial_add]
  rfl

lemma pair_eval_disjoint (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    pair (m.eval x) (m.eval y) = 0 := by
  rw [← m.eval_combine_left hx hy d, ← m.eval_combine_right hx hy d, pair_gateAct]
  exact m.pair_dial_of_disjoint (Finset.disjoint_coe.mp (d.mono hx.support hy.support))

lemma dist_eval_rename (x y : Chamber) (e : ℕ ↪ ℕ) :
    dist (m.eval (x.rename e)) (m.eval (y.rename e)) = dist (m.eval x) (m.eval y) := by
  obtain ⟨g, -, h⟩ := m.realize_rename_id e (x.bits ∪ y.bits)
  rw [← h x (x.on_bits.mono (Finset.coe_subset.mpr Finset.subset_union_left)),
    ← h y (y.on_bits.mono (Finset.coe_subset.mpr Finset.subset_union_right)), dist_gateAct]

lemma ch_eval (hx : x.On I) : m.Ch I (m.eval x) := ⟨_,hx,rfl⟩

lemma ch_dial (a : Vec) (h : ↑a.support ⊆ I) : m.Ch I (m.dial a) :=
  ⟨⟨1,a⟩, ⟨Gate.on_one _, h⟩, m.eval_one a⟩

lemma ch_zero (I : Set ℕ) : m.Ch I 0 :=
  m.dial_zero ▸ m.ch_dial 0 (by simp)

variable {m} {x y : X}

lemma Ch.mono (hx : m.Ch I x) (le : I ⊆ J) : m.Ch J x := by
  obtain ⟨_,h,rfl⟩ := hx
  exact m.ch_eval (h.mono le)

lemma Ch.dil (hx : m.Ch I x) (s : ℝ) : m.Ch I (dil s x) := by
  rcases le_total s 0 with h|h
  · rw [dil_nonpos h]; exact m.ch_zero I
  obtain ⟨z,hz,rfl⟩ := hx
  rw [m.dil_eval h]
  exact m.ch_eval ⟨hz.gate, (Finset.coe_subset.mpr Finsupp.support_smul).trans hz.support⟩

lemma Ch.act (hx : m.Ch I x) {g : Gate} (hg : g.On I) : m.Ch I (m.act g x) := by
  obtain ⟨_,h,rfl⟩ := hx
  rw [m.act_eval]
  exact m.ch_eval ⟨hg.mul h.gate,h.support⟩

lemma Ch.cadd (hx : m.Ch I x) (hy : m.Ch J y) (d : Disjoint I J) :
    m.Ch (I ∪ J) (cadd x y) := by
  obtain ⟨_,h,rfl⟩ := hx
  obtain ⟨_,k,rfl⟩ := hy
  rw [← m.eval_combine h k d]
  exact m.ch_eval (h.combine k)

lemma Ch.pair_eq_zero (hx : m.Ch I x) (hy : m.Ch J y) (d : Disjoint I J) :
    pair x y = 0 := by
  obtain ⟨_,h,rfl⟩ := hx
  obtain ⟨_,k,rfl⟩ := hy
  exact m.pair_eval_disjoint h k d

lemma Tensor.dist_sq {x' y' : X} (t : m.Tensor) (d : Disjoint I J)
    (hx : m.Ch I x) (hx' : m.Ch I x') (hy : m.Ch J y) (hy' : m.Ch J y') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  obtain ⟨_,h₁,rfl⟩ := hx
  obtain ⟨_,h₂,rfl⟩ := hx'
  obtain ⟨_,h₃,rfl⟩ := hy
  obtain ⟨_,h₄,rfl⟩ := hy'
  exact t d h₁ h₂ h₃ h₄

end Meter
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF
open Conjectures.Bsd.ShaAvTensorV1.AR Filter Topology

namespace Chamber

abbrev Sample := Gate × (ℕ →₀ ℚ)

def ofSample (x : Sample) : Chamber := ⟨x.1, x.2.mapRange (↑) Rat.cast_zero⟩

lemma sample_approx {X : Type*} [Flags X] (m : Meter X) (e : ℕ ↪ ℕ) (z : Chamber) :
    ∃ q : ℕ → Sample, Tendsto (fun n => m.eval ((ofSample (q n)).rename e)) atTop
      (𝓝 (m.eval (z.rename e))) := by
  have ex (x : ℝ) : ∃ u : ℕ → ℚ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x) ∧
      (x = 0 → ∀ n, u n = 0) := by
    by_cases h : x = 0
    · exact ⟨0, by simp [h], fun _ _ => rfl⟩
    obtain ⟨u, _, _, hu⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
      (fun _ _ => Rat.cast_le.mpr) x
    exact ⟨u, hu, fun hx => (h hx).elim⟩
  choose u lim zero using ex
  let q : ℕ → Sample := fun n => ⟨z.gate, z.vec.mapRange (u · n) (zero _ rfl n)⟩
  let a (n) := (ofSample (q n)).vec
  have sub (n) : (a n - z.vec).support ⊆ z.vec.support := by
    dsimp only [a, q, ofSample]
    exact Finsupp.support_sub.trans (Finset.union_subset
      (Finsupp.support_mapRange.trans Finsupp.support_mapRange) Finset.Subset.rfl)
  have vlim : Tendsto (fun n => varianceBits (a n - z.vec)) atTop (𝓝 0) := by
    have bit (i) : Tendsto (fun n => ((a n - z.vec) i)^2) atTop (𝓝 0) := by
      simpa [a, q, ofSample] using ((lim (z.vec i)).sub_const (z.vec i)).pow 2
    simpa [varianceBits_eq (sub _)] using (tendsto_finsetSum z.vec.support
      (fun i _ => bit i)).const_mul (Real.log 2)
  refine ⟨q, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  simp only [m.dist_eval_rename]
  change Tendsto (fun n => dist (gateAct m.action z.gate (m.dial (a n)))
      (gateAct m.action z.gate (m.dial z.vec))) _ _
  simpa [dist_gateAct, ← m.dial_dist_sq, Real.sqrt_sq dist_nonneg] using (vlim.const_mul (rate X)).sqrt

end Chamber
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

open Filter Set Conjectures.Bsd.ShaAvTensorV1.AR Topology

namespace Conjectures.Bsd.ShaAvTensorV1.CS
open CompleteSublattice

section
variable {L : Type*} [CompleteLattice L] (S : CompleteSublattice L)

theorem sup_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  S.supClosed' hx hy

theorem inf_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  S.infClosed' hx hy

theorem iSup_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨆ i, f i ∈ S :=
  sSupClosed (range_subset_iff.mpr h)

theorem iInf_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨅ i, f i ∈ S :=
  sInfClosed (range_subset_iff.mpr h)

instance instInfSet : InfSet (CompleteSublattice L) where
  sInf t := CompleteSublattice.mk' {x | ∀ s ∈ t, x ∈ s}
    (fun _ h s hs => sSupClosed fun _ hu => h hu s hs)
    (fun _ h s hs => sInfClosed fun _ hu => h hu s hs)

lemma Family.mem_sInf {x : L} {t : Set (CompleteSublattice L)} :
    x ∈ sInf t ↔ ∀ s ∈ t, x ∈ s := Iff.rfl

instance instCompleteLattice : CompleteLattice (CompleteSublattice L) where
  __ := completeLatticeOfInf _ fun _ =>
    ⟨fun s hs _ h => Family.mem_sInf.mp h s hs, fun _ h _ hx => Family.mem_sInf.mpr fun _ hs => h hs hx⟩
  top := ⊤
  le_top _ _ _ := mem_univ _
  inf s t := CompleteSublattice.mk' (s ∩ t : Set L)
    (fun _ h => ⟨sSupClosed fun _ hu => (h hu).1, sSupClosed fun _ hu => (h hu).2⟩)
    (fun _ h => ⟨sInfClosed fun _ hu => (h hu).1, sInfClosed fun _ hu => (h hu).2⟩)
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h k _ hx := ⟨h hx, k hx⟩

lemma Family.mem_iInf {x : L} {ι : Sort*} {f : ι → CompleteSublattice L} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by simp [iInf, Family.mem_sInf]

lemma Family.mem_inf {x : L} {s t : CompleteSublattice L} :
    x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t := Iff.rfl

lemma Family.mem_top (x : L) : x ∈ (⊤ : CompleteSublattice L) := mem_univ _

lemma Family.ext {s t : CompleteSublattice L} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t :=
  SetLike.ext h

end
end Conjectures.Bsd.ShaAvTensorV1.CS

namespace Conjectures.Bsd.ShaAvTensorV1.SF

lemma tendsto_finset_sup {ι L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [SupConvergenceClass L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.sup f) atTop (𝓝 (⨆ i, f i)) := by
  have : (⨆ s : Finset ι, s.sup f) = ⨆ i, f i :=
    le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup _ i)
      (iSup_le fun i => le_iSup_of_le {i} (by simp))
  rw [← this]
  exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)

lemma tendsto_finset_inf {ι L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.inf f) atTop (𝓝 (⨅ i, f i)) :=
  tendsto_finset_sup (L := Lᵒᵈ) f

variable {L : Type*} [RankLat L]

lemma gap_le_dist (x y : L) : gap x y ≤ dist x y := by
  rw [dist_eq_d1]
  exact le_add_of_nonneg_right (gap_nonneg ..)

lemma gap_iSup_le {ι : Type*} (f : ι → L) (x : L) {b : ι → ℝ} {r : ℝ}
    (hb : HasSum b r) (h : ∀ i, gap (f i) x ≤ b i) :
    gap (⨆ i, f i) x ≤ r :=
  le_of_tendsto_of_tendsto' (tendsto_gap (tendsto_finset_sup f) tendsto_const_nhds) hb
    (fun s => (gap_sup_sum s f x).trans (Finset.sum_le_sum fun i _ => h i))

end Conjectures.Bsd.ShaAvTensorV1.SF

namespace Conjectures.Bsd.ShaAvTensorV1.CS
open CompleteSublattice

open Conjectures.Bsd.ShaAvTensorV1.SF

variable {L : Type*} [RankLat L]

def ofClosed (s : Set L) (bot : ⊥ ∈ s) (top : ⊤ ∈ s)
    (sup : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊔ y ∈ s)
    (inf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s) (cl : IsClosed s) :
    CompleteSublattice L where
  carrier := s
  supClosed' _ hx _ hy := sup hx hy
  infClosed' _ hx _ hy := inf hx hy
  sSupClosed' t h := by
    rw [sSup_eq_iSup']
    exact cl.mem_of_tendsto (tendsto_finset_sup _) (.of_forall fun _ =>
      Finset.sup_mem s bot (fun _ hx _ hy => sup hx hy) _ _ fun i _ => h i.property)
  sInfClosed' t h := by
    rw [sInf_eq_iInf']
    exact cl.mem_of_tendsto (tendsto_finset_inf _) (.of_forall fun _ =>
      Finset.inf_mem s top (fun _ hx _ hy => inf hx hy) _ _ fun i _ => h i.property)

lemma isClosed (S : CompleteSublattice L) : IsClosed (S : Set L) := by
  apply isClosed_of_closure_subset
  intro x hx
  let y := sInf ((S : Set L) ∩ Ici x)
  have ym : y ∈ S := sInfClosed inter_subset_left
  have xy : x ≤ y := le_sInf fun _ h => h.2
  suffices yx : y ≤ x from le_antisymm yx xy ▸ ym
  by_contra ne
  have pos : 0 < gap y x := by
    rw [gap_of_ge xy]
    exact sub_pos_of_lt (strictMono_len (lt_of_le_not_ge xy ne))
  obtain ⟨ε, εpos, εlt⟩ := exists_between pos
  let b := fun n : ℕ => ε / 2 / 2 ^ n
  have sum : HasSum b ε := hasSum_geometric_two' _
  choose f fm fd using fun n => Metric.mem_closure_iff.mp hx (b n) (by unfold b; positivity)
  have d n : dist (f n) x ≤ b n := by rw [dist_comm]; exact (fd n).le
  have lim : Tendsto f atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) d sum.summable.tendsto_atTop_zero)
  have yi : y ≤ ⨆ i, f i := sInf_le
    ⟨iSup_mem S fm, le_of_tendsto' lim (le_iSup _)⟩
  exact εlt.not_ge ((gap_mono_left yi x).trans
    (gap_iSup_le f x sum fun n => (gap_le_dist ..).trans (d n)))

variable (S : CompleteSublattice L)

instance instValLat : ValLat S where
  len x := len (x : L)
  len_mono _ _ h := len_mono h
  len_val x y := len_val (x : L) y

instance instRankLat : RankLat S where
  len_bot := len_bot (L := L)
  dist_eq_d1 x y := dist_eq_d1 (x : L) y
  strict := ⟨fun _ _ h => strictMono_len (L := L) h⟩
  complete := (isClosed S).completeSpace_coe

lemma len_eq (x : S) : len x = len (x : L) := rfl
lemma gap_eq (x y : S) : gap x y = gap (x : L) y := rfl
lemma total_eq : total S = total L := rfl

end Conjectures.Bsd.ShaAvTensorV1.CS
end
end
end

section

section
noncomputable section

open MeasureTheory Filter

namespace Conjectures.Bsd.ShaAvTensorV1.AR

variable {X : Type*} [Flags X] {S : Set X}

def MaxFlat.lattice [CutTheory X] (h : MaxFlat S) : CompleteSublattice (Obj X) :=
  Conjectures.Bsd.ShaAvTensorV1.CS.ofClosed {U | ind U ∈ S} h.patch.bot_mem h.patch.top_mem
    (fun {_ _} => h.patch.sup_mem) (fun {_ _} => h.patch.inf_mem) (h.closed.preimage continuous_ind)

lemma MaxFlat.mem_lattice [CutTheory X] (h : MaxFlat S) {U : Obj X} :
    U ∈ h.lattice ↔ ind U ∈ S := Iff.rfl

namespace ScoreLaw

variable {μ : Measure (X → ℝ)} {c : ℝ} (h : ScoreLaw S μ c)
include h

lemma seen_mono {U V} (hu : ind U ∈ S) (hv : ind V ∈ S) (le : U ≤ V) :
    seen U ≤ᵐ[μ] seen V := by
  have e := h.seen_inf hu hv
  rw [inf_eq_left.mpr le] at e
  exact e.mono fun _ hw h => (hw.mp h).2

lemma seen_le_iff [CutTheory X] (hs : MaxFlat S)
    {U V} (hu : ind U ∈ S) (hv : ind V ∈ S) (hc : c ≠ 0 := by exact one_ne_zero) :
    seen U ≤ᵐ[μ] seen V ↔ U ≤ V := by
  refine ⟨fun le => ?_, h.seen_mono hu hv⟩
  apply inf_eq_left.mp
  apply eq_of_len_eq inf_le_left
  apply mul_left_cancel₀ hc
  rw [← h.measure_seen (hs.patch.inf_mem hu hv), ← h.measure_seen hu]
  apply measureReal_congr
  refine (h.seen_inf hu hv).trans ?_
  filter_upwards [le] with ω hω
  exact ⟨fun hw => hw.1, fun hw => ⟨hw, hω hw⟩⟩

end ScoreLaw

end Conjectures.Bsd.ShaAvTensorV1.AR

namespace Conjectures.Bsd.ShaAvTensorV1.SF
open Conjectures.Bsd.ShaAvTensorV1.AR

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]

lemma inf_le_cut_cadd (x y : X) (a b : ℝ) :
    cut x a ⊓ cut y b ≤ cut (cadd x y) (a + b) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  have hu := hs.cut_mem hx a
  have hv := hs.cut_mem hy b
  apply (h.seen_le_iff hs (hs.patch.inf_mem hu hv) (hs.cut_mem hz _)).mp
  filter_upwards [h.seen_inf hu hv, h.seen_cut hx a, h.seen_cut hy b, h.seen_cut hz (a + b),
    h.ae_cadd hx hy] with ω hi ha hb hcz e hw
  exact hcz.mpr ((add_le_add (ha.mp (hi.mp hw).1) (hb.mp (hi.mp hw).2)).trans_eq e.symm)

lemma cut_cadd_le (x y : X) {s t : ℝ} (hst : s < t) :
    cut (cadd x y) t ≤ ⨆ a, cut x a ⊓ cut y (s - a) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  let U a := cut x a ⊓ cut y (s - a)
  let V := ⨆ a, U a
  have hu a : ind (U a) ∈ S := hs.patch.inf_mem (hs.cut_mem hx a) (hs.cut_mem hy _)
  have hv : ind V ∈ S := Conjectures.Bsd.ShaAvTensorV1.CS.iSup_mem hs.lattice (f := U) hu
  have hr : ∀ᵐ ω ∂μ, ∀ a : ℚ, (a : ℝ) ≤ ω x → s - a ≤ ω y → ω ∈ seen V := by
    rw [ae_all_iff]
    intro a
    have repr := (h.seen_inf (hs.cut_mem hx (a : ℝ)) (hs.cut_mem hy (s - a))).trans
      ((h.seen_cut hx _).inter (h.seen_cut hy _))
    filter_upwards [repr, h.seen_mono (hu _) hv (le_iSup U _)] with ω hω hle
    exact fun ha hb => hle (hω.mpr ⟨ha, hb⟩)
  apply (h.seen_le_iff hs (hs.cut_mem hz t) hv).mp
  filter_upwards [h.seen_cut hz t, hr, h.ae_cadd hx hy] with ω hct hr e ht
  have ht' : t ≤ ω (cadd x y) := hct.mp ht
  obtain ⟨a, ha, hb⟩ := exists_rat_btwn (show s - ω y < ω x by linarith)
  exact hr a hb.le (by linarith)

omit [CutTheory X] [ScoreTheory X] in
lemma le_cut_of_forall_lt {x : X} {U : Obj X} {t : ℝ} (h : ∀ s, s < t → U ≤ cut x s) :
    U ≤ cut x t :=
  ge_of_tendsto ((isFil_cut x).left t |>.mono Set.Iio_subset_Iic_self)
    (mem_of_superset self_mem_nhdsWithin h)

lemma cut_cadd (x y : X) (t : ℝ) :
    cut (cadd x y) t = ⨅ s < t, ⨆ a, cut x a ⊓ cut y (s - a) := by
  refine le_antisymm (le_iInf₂ fun s hs => cut_cadd_le x y hs) ?_
  refine le_cut_of_forall_lt fun s hs => iInf₂_le_of_le s hs <| iSup_le fun a => ?_
  simpa using inf_le_cut_cadd x y a (s - a)

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Conjectures.Bsd.ShaAvTensorV1.AR

variable {X : Type*} [Flags X]

def Lives (D : CompleteSublattice (Obj X)) (x : X) : Prop :=
  ∀ t, cut x t ∈ D

variable {D E : CompleteSublattice (Obj X)} {x y : X}

lemma Lives.mono (h : D ≤ E) (hx : Lives D x) : Lives E x :=
  fun t => h (hx t)

lemma lives_ind {U : Obj X} : Lives D (ind U) ↔ U ∈ D := by
  constructor
  · intro hx; simpa [cut_ind, not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one)] using hx 1
  · intro hx t; rw [cut_ind]
    split_ifs
    · exact D.top_mem
    · exact hx
    · exact D.bot_mem

lemma lives_zero (D : CompleteSublattice (Obj X)) : Lives D (0 : X) := by
  intro t
  rw [cut_zero]; split
  · exact D.top_mem
  · exact D.bot_mem

lemma Lives.shift (hx : Lives D x) (s : ℝ) : Lives D (shift x s) := by
  intro t
  rw [cut_shift]
  exact hx _

lemma lives_anchor (D : CompleteSublattice (Obj X)) (s : ℝ) : Lives D (anchor s : X) :=
  (lives_zero D).shift s

lemma Lives.dil (hx : Lives D x) (s : ℝ) : Lives D (dil s x) := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h]; exact lives_zero _
  intro t; rw [cut_dil h]; exact hx _

variable [CutTheory X]

lemma Lives.inf (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊓ y) := by
  intro t; rw [cut_inf]
  exact Conjectures.Bsd.ShaAvTensorV1.CS.inf_mem D (hx t) (hy t)

lemma Lives.sup (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊔ y) := by
  intro t; rw [cut_sup]
  exact Conjectures.Bsd.ShaAvTensorV1.CS.sup_mem D (hx t) (hy t)

lemma lives_closed (D : CompleteSublattice (Obj X)) : IsClosed {x : X | Lives D x} :=
  closed_supported (Conjectures.Bsd.ShaAvTensorV1.CS.isClosed D)

variable [ScoreTheory X]

lemma Lives.cadd (hx : Lives D x) (hy : Lives D y) : Lives D (cadd x y) := by
  intro t
  rw [cut_cadd]
  exact Conjectures.Bsd.ShaAvTensorV1.CS.iInf_mem D fun _ => Conjectures.Bsd.ShaAvTensorV1.CS.iInf_mem D fun _ => Conjectures.Bsd.ShaAvTensorV1.CS.iSup_mem D fun _ => Conjectures.Bsd.ShaAvTensorV1.CS.inf_mem D (hx _) (hy _)

lemma Lives.chord (hx : Lives D x) (hy : Lives D y) (t) : Lives D (chord x y t) := by
  rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _)

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]

lemma lives_indic {D : CompleteSublattice L} {U : L} : Lives D (indic U) ↔ U ∈ D :=
  lives_ind

lemma lives_closed_F (D : CompleteSublattice L) : IsClosed {x : F L | Lives D x} :=
  lives_closed (X := F L) D

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

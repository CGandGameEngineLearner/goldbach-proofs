import Conjectures.Goldbach.DswStepGammaProgression.ToricWeight

/- Cubic interaction for characteristic two. Adapted from TgfqtShort/ToricWeight by @lovelytoady, 354e3d8172. -/
noncomputable section
namespace GammaProg.RH

section
open Finset
open scoped Classical BigOperators
open GammaDwork Filter Module HilbertStep
open scoped Topology

namespace Toric

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] (F : Fan I S)
namespace Fan
variable (u v : T → S)

def comboTri (t : T) := F.ray (u t) + F.ray (u t) + F.ray (v t)
def enlargedTri : S ⊕ T → Option I → ℤ :=
  Sum.elim (pad I ℤ ∘ F.ray) (fun t => attach (F.comboTri u v t) 1)

theorem enlarged_leftTri (s : S) :
    F.enlargedTri u v (.inl s) = pad I ℤ (F.ray s) := rfl
theorem enlarged_rightTri (t : T) :
    F.enlargedTri u v (.inr t) = attach (F.comboTri u v t) 1 := rfl

theorem enlarged_unitTri (e : S ⊕ T) :
    ∑ i, (attach F.linear (-2) i) * F.enlargedTri u v e i = 1 := by
  rw [Fintype.sum_option]
  cases e with
  | inl s =>
    rw [enlarged_leftTri]
    simp only [(attach_at _ _).1,(attach_at _ _).2]
    change (-2:ℤ)*0 + ∑ i, F.linear i * F.ray s i = 1
    rw [F.unit,mul_zero,zero_add]
  | inr t =>
    rw [enlarged_rightTri]
    simp only [(attach_at _ _).1,(attach_at _ _).2,comboTri,Pi.add_apply,mul_add,sum_add_distrib,F.unit]
    norm_num

theorem enlarged_fullTri [Nonempty T] :
    Submodule.span ℚ (Set.range (castQ (Option I) ∘ F.enlargedTri u v)) = ⊤ := by
  let W := Submodule.span ℚ (Set.range (castQ (Option I) ∘ F.enlargedTri u v))
  have h₁ (x : I → ℚ) : pad I ℚ x ∈ W := by
    have hW : ⊤ ≤ W.comap (pad I ℚ) := by
      rw [← F.full,Submodule.span_le]
      rintro _ ⟨s,rfl⟩
      change pad I ℚ (castQ I (F.ray s)) ∈ W
      rw [← pad_cast,← F.enlarged_leftTri u v]
      exact Submodule.subset_span ⟨Sum.inl s,rfl⟩
    exact hW (Submodule.mem_top (x:=x))
  have h₂ : top I ℚ ∈ W := by
    obtain ⟨t⟩ := (inferInstance : Nonempty T)
    have ht : castQ (Option I) (F.enlargedTri u v (.inr t)) ∈ W :=
      Submodule.subset_span ⟨Sum.inr t,rfl⟩
    rw [enlarged_rightTri,attach_cast,attach,one_smul] at ht
    exact (W.add_mem_iff_right (h₁ _)).mp ht
  refine top_unique fun x _ => ?_
  rw [← reconstruct x,attach]
  exact W.add_mem (h₁ _) (W.smul_mem _ h₂)

def raiseTri [Nonempty T] : Fan (Option I) (S ⊕ T) where
  ray := F.enlargedTri u v
  linear := attach F.linear (-2)
  unit := F.enlarged_unitTri u v
  full := F.enlarged_fullTri u v
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] (F : Fan I S)
namespace Fan
variable (u v : T → S)
variable [Nonempty T]

theorem pad_in_coneTri (x : F.cone) : pad I ℤ x.val ∈ (F.raiseTri u v).cone := by
  intro f hf
  rw [pad_cast]
  refine x.property (f.comp (pad I ℚ)) (fun s => ?_)
  have h := hf (Sum.inl s)
  change 0 ≤ f (castQ (Option I) (pad I ℤ (F.ray s))) at h
  rw [pad_cast] at h
  exact h

theorem strip_in_coneTri (x : (F.raiseTri u v).cone) : strip I ℤ x.val ∈ F.cone := by
  intro f hf
  have he : castQ I (strip I ℤ x.val) = strip I ℚ (castQ (Option I) x.val) := rfl
  rw [he]
  apply x.property (f.comp (strip I ℚ))
  intro e
  change 0 ≤ f (strip I ℚ (castQ (Option I) (F.enlargedTri u v e)))
  cases e with
  | inl e => rw [enlarged_leftTri,pad_cast,strip_pad];exact hf e
  | inr t =>
    have ht : strip I ℚ (top I ℚ) = 0 := rfl
    rw [enlarged_rightTri,attach_cast,attach,one_smul,map_add,ht,add_zero,strip_pad,comboTri,
       map_add,map_add,map_add,map_add]
    exact add_nonneg (add_nonneg (hf _) (hf _)) (hf _)

theorem none_posTri (x : (F.raiseTri u v).cone) : 0 ≤ x.val none := by
  have h (e : S ⊕ T) : (0:ℚ) ≤ castQ (Option I) (F.enlargedTri u v e) none := by
    rw [coord_cast]
    cases e with
    | inl e =>
      rw [enlarged_leftTri]
      change (0:ℚ) ≤ ((0:ℤ):ℚ)
      norm_num
    | inr t => rw [enlarged_rightTri,(attach_at _ _).1];norm_num
  have hh := x.property (LinearMap.proj none) h
  change (0:ℚ) ≤ (x.val none:ℚ) at hh
  exact_mod_cast hh

def raiseInsTri : F.cone →+ (F.raiseTri u v).cone where
  toFun x := ⟨pad I ℤ x.val,F.pad_in_coneTri u v x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def edgeNTri : (F.raiseTri u v).cone →+ ℕ where
  toFun x := (x.val none).toNat
  map_zero' := rfl
  map_add' x y := Int.toNat_add (F.none_posTri u v x) (F.none_posTri u v y)
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] (F : Fan I S)
namespace Fan
variable (u v : T → S)
variable [Nonempty T]

theorem raiseIns_valTri (x : F.cone) : (F.raiseInsTri u v x).val = pad I ℤ x.val := rfl

theorem raiseIns_degreeTri (x : F.cone) :
    (F.raiseTri u v).degree (F.raiseInsTri u v x) = F.degree x := by
  apply Nat.cast_injective (R:=ℤ)
  rw [cast_degree,cast_degree,raiseIns_valTri]
  change (∑ i, attach F.linear (-2) i * pad I ℤ x.val i) = _
  rw [Fintype.sum_option]
  simp only [(attach_at _ _).1,(attach_at _ _).2]
  change (-2:ℤ)*0 + F.height x.val = F.height x.val
  rw [mul_zero,zero_add]

theorem edge_zeroTri (x : (F.raiseTri u v).cone) :
    F.edgeNTri u v x = 0 ↔ x ∈ Set.range (F.raiseInsTri u v) := by
  constructor
  · intro h
    have he : x.val none = 0 := by
      have hh : (x.val none).toNat = 0 := h
      have := F.none_posTri u v x
      omega
    exact ⟨⟨_,F.strip_in_coneTri u v x⟩,Subtype.ext (pad_eq he)⟩
  · rintro ⟨y,rfl⟩
    rfl

def baseFaceTri : Face F (F.raiseTri u v) where
  ins := F.raiseInsTri u v
  inj := by
    intro x y h
    exact Subtype.ext (congrArg (strip I ℤ) (congrArg Subtype.val h))
  level := F.raiseIns_degreeTri u v
  enter _ := rfl
  edge := F.edgeNTri u v
  low := F.edge_zeroTri u v
  high t := by
    change 0 < (attach (F.comboTri u v t) 1 none).toNat
    rw [(attach_at _ _).1]
    decide
  axis j := by
    cases j with
    | none => exact Or.inl fun _ => rfl
    | some i => exact Or.inr ⟨i,fun _ => rfl⟩
end Fan

end

end Toric

end

section
open Finset Filter
open scoped Classical Topology BigOperators

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open scoped ComplexConjugate

namespace PhasePath
variable {A U : Type} [Fintype A] [Fintype U] {k : ℕ}
variable {K I : Type} [Field K] [Fintype K] [Fintype I] {ψ : AddChar K ℂ}

def chainTri (x : A → I → K) (z : Fin (k+1) → A) :=
  ∑ i : Fin k, (fun j => x (z i.castSucc) j ^ 2) ⬝ᵥ x (z i.succ)

def combinedTri (F D : Fin (k+1) → A → K) (x : A → I → K) (z : Fin (k+1) → A) (h : K) :=
  (∑ i, F i (z i)) + h * ((∑ i, D i (z i)) + chainTri x z)

theorem phase_boundTri (h2 : Function.Injective (fun z : K => z^2)) (hψ : ψ ≠ 1) {h : K} (hh : h ≠ 0)
    {x : A → I → K} (hx : Function.Injective x) (F D : Fin (k+1) → A → K) :
    ‖∑ z, ψ (combinedTri F D x z h)‖ ≤ (Real.sqrt (Fintype.card K)^Fintype.card I)^(k+2) := by
  let f := fun (i : Fin (k+1)) a => ψ (F i a + h*D i a)
  have he : (∑ z, ψ (combinedTri F D x z h)) =
      path f (fun a b => ψ (h*((fun j => x a j ^ 2) ⬝ᵥ x b))) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold term f combinedTri chainTri
    rw [mul_add,← add_assoc,mul_sum,← sum_add_distrib,mul_sum,ψ.map_add_eq_mul,on_sum,on_sum]
  have hq : Real.sqrt (Fintype.card (I → K)) =
      Real.sqrt (Fintype.card K)^Fintype.card I := by
    rw [Fintype.card_fun,Nat.cast_pow]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Fintype.card K)^Fintype.card I),
      ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  rw [he,← hq]
  have hi : Function.Injective (fun a j => x a j ^ 2) :=
    fun _ _ he => hx (funext fun j => h2 (congrFun he j))
  exact norm_path (dot_orth hψ hh hi) hx f fun _ _ => (AddChar.norm_apply _ _).le

theorem combined_boundTri (h2 : Function.Injective (fun z : K => z^2)) (hψ : ψ ≠ 1)
    {x : A → I → K} (hx : Function.Injective x) (F D : Fin (k+1) → A → K) :
    ‖∑ h : Kˣ, ∑ z, ψ (combinedTri F D x z h)‖ ≤
      (Fintype.card K:ℝ) * (Real.sqrt (Fintype.card K)^Fintype.card I)^(k+2) := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ (fun h _ => phase_boundTri h2 hψ h.ne_zero hx F D)).trans ?_
  rw [nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Fintype.card_le_of_injective _ Units.val_injective)) (by positivity)

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

namespace PhasePath
variable {q k N d r : ℕ} {z : ℂ}

def phasedTri (k N Q : ℕ) (w : ℂ) : Prop :=
  ∃ (K A I : Type) (_ : Field K) (_ : Fintype K) (_ : Fintype A) (_ : Fintype I)
    (ψ : AddChar K ℂ) (x : A → I → K) (F D : Fin (k+1) → A → K),
    Fintype.card K = Q ∧ Fintype.card I = N ∧ ψ ≠ 1 ∧ Function.Injective x ∧ Function.Injective (fun z : K => z^2) ∧
    ‖w‖ = ‖∑ h : Kˣ, ∑ u, ψ (combinedTri F D x u h)‖

theorem phasedTri.bound {Q : ℕ} (h : phasedTri k N Q z) :
    ‖z‖ ≤ (Q:ℝ) * (Real.sqrt Q^N)^(k+2) := by
  obtain ⟨K,A,I,_,_,_,_,ψ,x,F,D,rfl,rfl,hψ,hx,h2,he⟩ := h
  rw [he]
  exact combined_boundTri h2 hψ hx F D

def capturesTri (q N k : ℕ) (z : ℂ) : Prop :=
  ∃ d r : ℕ, 0 < d ∧ ∃ (eig : Fin r → ℂ) (i : Fin r), eig i = z^((k+1)*d) ∧
    ∀ s : ℕ, 1 ≤ s → phasedTri k N (q^(d*s)) (powers eig s)


theorem capturesTri.bound (hq : 0 < q) (h : capturesTri q N k z) :
    ‖z‖^(k+1) ≤ q * (Real.sqrt q^N)^(k+2) := by
  obtain ⟨d,r,hd,eig,i,hi,ht⟩ := h
  have hh (s : ℕ) (hs : 1 ≤ s) :
      ‖powers eig s‖ ≤ 1 * (((q:ℝ)*(Real.sqrt q^N)^(k+2))^d)^s := by
    rw [one_mul,← pow_mul,← rearrange q (by positivity)]
    simpa only [Nat.cast_pow] using (ht s hs).bound
  have hw := positive_poles (by norm_num) (by positivity) hh i
  rw [hi,norm_pow,pow_mul] at hw
  exact le_of_pow_le_pow_left₀ hd.ne' (by positivity) hw

theorem tensor_boundTri (hq : 0 < q) (h : ∀ k, capturesTri q N k z) :
    ‖z‖ ≤ Real.sqrt q^N := by
  by_contra! hh
  have hw := one_lt_div (show 0 < Real.sqrt q^N by positivity) |>.2 hh
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((q:ℝ)*Real.sqrt q^N) hw
  have he := hk.trans_le (pow_le_pow_right₀ hw.le (Nat.le_succ k))
  rw [div_pow,lt_div_iff₀ (by positivity)] at he
  have hb := (h k).bound hq
  rw [show k+2 = 1+(k+1) by omega, pow_add _ 1, pow_one,← mul_assoc] at hb
  exact he.not_ge hb

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

namespace PhasePath
open Module
open scoped QuotientGroup

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable [IsAlgClosed K] [CharZero K]
variable [FiniteDimensional K V] [FiniteDimensional K W]
variable {T : Module.End K V} {S : Module.End K W} {a : K} {q N k d : ℕ}


def linkTri (ι : K →+* ℂ) (q N k : ℕ) (T : Module.End K V) : Prop :=
  ∃ d : ℕ, 0 < d ∧
  ∃ (U W : Type) (_ : AddCommGroup U) (_ : AddCommGroup W) (_ : Module K U)
    (_ : Module K W) (_ : FiniteDimensional K U) (_ : FiniteDimensional K W)
    (R : Module.End K U) (S : Module.End K W) (π : U →ₗ[K] W),
    Function.Surjective π ∧ (∀ x, π (R x) = S (π x)) ∧
    (∀ s : ℕ, 1 ≤ s → LinearMap.trace K W (S^s) =
      (LinearMap.trace K V (T^(d*s)))^(k+1)) ∧
    ∀ s : ℕ, 1 ≤ s → phasedTri k N (q^(d*s)) (ι (LinearMap.trace K U (R^s)))

theorem linkTri.capture {ι : K →+* ℂ} (h : linkTri ι q N k T) (ha : T.HasEigenvalue a) (h0 : a ≠ 0) :
    capturesTri q N k (ι a) := by
  obtain ⟨d,hd,U,E,_,_,_,_,_,_,R,S,π,hp,hr,ht,hs⟩ := h
  have hm := eigen_up π hp hr (tensor_eigen ha h0 ht)
  obtain ⟨α,hα,he⟩ := log_spectrum _ U rfl R
  obtain ⟨i,hi⟩ := (hα _).mp hm
  refine ⟨d,finrank K U,hd,(fun i => ι (α i)),i,by simp only [hi,map_pow],?_⟩
  intro s h1
  have hu : powers (fun i => ι (α i)) s = -ι (LinearMap.trace K U (R^s)) := by
    rw [he,map_sum,← sum_neg_distrib]
    simp only [powers,map_pow]
  obtain ⟨A,B,I,_,_,_,_,ψ,x,F,D,hq,hN,hψ,hx,h2,hc⟩ := hs s h1
  exact ⟨A,B,I,_,_,_,_,ψ,x,F,D,hq,hN,hψ,hx,h2,by rw [hu,norm_neg,hc]⟩

theorem linked_boundTri (ι : K →+* ℂ) (hq : 0 < q) (h : ∀ k, linkTri ι q N k T) :
    ‖ι (LinearMap.trace K V T)‖ ≤ (finrank K V:ℝ) * Real.sqrt q^N := by
  obtain ⟨α,hα,he⟩ := log_spectrum _ V rfl T
  have ht := he 1
  simp only [pow_one] at ht
  rw [ht,map_sum]
  have hβ (i) : ‖ι (α i)‖ ≤ Real.sqrt q^N := by
    by_cases hz : α i = 0
    · rw [hz,map_zero,norm_zero]; positivity
    exact tensor_boundTri hq fun k => (h k).capture ((hα _).mpr ⟨i,rfl⟩) hz
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun i _ => hβ i)).trans_eq
    (by rw [nsmul_eq_mul,card_univ,Fintype.card_fin]))

end PhasePath

end

end

section
open Finset
open scoped Classical BigOperators
open GammaDwork Filter Module HilbertStep
open scoped Topology

namespace Toric

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S]
namespace Fan
variable (F : Fan I S) (a : I → S) (k : ℕ)

def stackTri [Nonempty S] : Fan (Option (Fin (k+1) × I)) (Pieces I S k) :=
  (F.spread (Fin (k+1))).raiseTri (left a k) (right a k)

def stackFaceTri [Nonempty S] : Face (F.spread (Fin (k+1))) (F.stackTri a k) :=
  (F.spread (Fin (k+1))).baseFaceTri (left a k) (right a k)


def goodPathTri [Nonempty S] (b : S → Bar p) : Prop :=
  ∀ k : ℕ, ∃ c : Copies S k → Bar p, (F.stackTri a k).ND (residue (ink (paint k I b c)))

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {K : Type} [Field K]

theorem cap_quadTri [Fintype I] (h : Kˣ) (x : I → Kˣ) (m n : I → ℤ) :
    monom (capTor h x) (attach (m+m+n) 1) = (h:K) * (monom x m ^ 2 * monom x n) := by
  rw [cap_monom,zpow_one,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,sq]


end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {d s k : ℕ} (F : Fan I S) (a : I → S) (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (c : Copies S k → Bar p) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (h : fixed (paint k I b c) (p^d))


def squaresTri (i : Fin (k+1)) (x : Tor I p d s) : Ext p d s :=
  ∑ e, fieldCoeff (paint k I b c) hd hs h (.inr (.inl (i,e))) * monom x (F.ray e) ^ 3

def weightedRayTri (x : Tor (Option (Fin (k+1) × I)) p d s) (e : Pieces I S k) :=
  fieldCoeff (paint k I b c) hd hs h e * monom x ((F.stackTri a k).ray e)

variable (z : (Ext p d s)ˣ) (x : Fin (k+1) → Tor I p d s)

omit [Fintype S] in
theorem old_partTri (i : Fin (k+1)) (e : S) :
    weightedRayTri F a b c hd hs h (capTor z (Function.uncurry x)) (.inl (i,e)) =
      fieldCoeff b hd hs (color_fixed b c h) e * monom (x i) (F.ray e) := by
  change fieldCoeff b hd hs (color_fixed b c h) e *
    monom (capTor z (Function.uncurry x)) (pad _ ℤ (send I ℤ i (F.ray e))) = _
  rw [cap_pad,mono_send]

omit [Fintype S] in
theorem square_partTri (i : Fin (k+1)) (e : S) :
    weightedRayTri F a b c hd hs h (capTor z (Function.uncurry x)) (.inr (.inl (i,e))) =
      z.val * (fieldCoeff (paint k I b c) hd hs h (.inr (.inl (i,e))) * monom (x i) (F.ray e) ^ 3) := by
  rw [weightedRayTri]
  change _ * monom (capTor z (Function.uncurry x))
    (attach (send I ℤ i (F.ray e) + send I ℤ i (F.ray e) + send I ℤ i (F.ray e)) 1) = _
  rw [cap_quadTri,mono_send,mul_left_comm,pow_succ _ 2]

omit [Fintype S] in
theorem cross_partTri (i : Fin k) (j : I) :
    weightedRayTri F a b c hd hs h (capTor z (Function.uncurry x)) (.inr (.inr (i,j))) =
      z.val * (markCoord F a (x i.castSucc) j ^ 2 * markCoord F a (x i.succ) j) := by
  have he : fieldCoeff (paint k I b c) hd hs h (.inr (.inr (i,j))) = 1 := Subtype.ext rfl
  rw [weightedRayTri,he,one_mul]
  change monom (capTor z (Function.uncurry x))
    (attach (send I ℤ i.castSucc (F.ray (a j)) + send I ℤ i.castSucc (F.ray (a j)) + send I ℤ i.succ (F.ray (a j))) 1) = _
  rw [cap_quadTri,mono_send,mono_send]
  rfl
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {d s k : ℕ} (F : Fan I S) (a : I → S) (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (c : Copies S k → Bar p) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (h : fixed (paint k I b c) (p^d))

theorem evaluationTri (z : (Ext p d s)ˣ) (x : Fin (k+1) → Tor I p d s) :
    fieldVal (paint k I b c) (F.stackTri a k) hd hs h (capTor z (Function.uncurry x)) =
      combinedTri (fun _ : Fin (k+1) => fieldVal b F hd hs (color_fixed b c h))
      (squaresTri F b c hd hs h) (markCoord F a) x z := by
  change (∑ e, weightedRayTri F a b c hd hs h (capTor z (Function.uncurry x)) e) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,old_partTri,square_partTri,cross_partTri,combinedTri,squaresTri,chainTri,
    dotProduct,mul_add,Finset.mul_sum,fieldVal]


end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {d s k : ℕ} (F : Fan I S) (a : I → S) (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (c : Copies S k → Bar p) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (h : fixed (paint k I b c) (p^d))

variable (ι : ℂ_[p] ≃+* ℂ)

theorem stack_sumTri :
    ι (∑ x, phaseChar p d s (fieldVal (paint k I b c) (F.stackTri a k) hd hs h x)) =
      ∑ z : (Ext p d s)ˣ, ∑ x, castPhase ι d s
        (combinedTri (fun _ : Fin (k+1) => fieldVal b F hd hs (color_fixed b c h))
          (squaresTri F b c hd hs h) (markCoord F a) x z) := by
  rw [map_sum,← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_bijective _ (glueTor (Fin (k+1)) I (Ext p d s)).bijective
  rintro ⟨z,x⟩
  exact congrArg (fun y => ι (phaseChar p d s y)) (evaluationTri F a b c hd hs h z x).symm

include hd hs h in
theorem phased_traceTri (h2 : p=2) (ha : F.marking (p:=p) a) {B : Type} [Fintype B]
    (N : Model ((F.stackTri a k).D (ink (paint k I b c))) B) :
    phasedTri k (Fintype.card I) (p^(d*s)) (ι (LinearMap.trace ℂ_[p] _
      ((neutral (F.stackTri a k)).matrix _ N d ^ s))) := by
  refine ⟨Ext p d s,Tor I p d s,I,inferInstance,inferInstance,inferInstance,inferInstance,
    castPhase ι d s,markCoord F a,(fun _ => fieldVal b F hd hs (color_fixed b c h)),
    squaresTri F b c hd hs h,card_fqSubfield p d s hd hs,rfl,nontriv ι d s,mark_inj F a ha,?_,?_⟩
  · subst p
    exact (frobenius (Ext 2 d s) 2).injective
  rw [neutral_trace _ ι N hd hs h,map_mul,map_pow,map_neg,map_one,
    norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  congr 1
  convert stack_sumTri F a b c hd hs h ι using 1
  all_goals congr!
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {F : Fan I S} {a : I → S} {d k : ℕ} (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (R : Spin F) (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B]
    (N : Model (F.D (ink b)) B)

theorem stack_linkTri (h2 : p=2) (hd : 1 ≤ d) (h : R.valid b (p^d))
    (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a)
    (hc : F.goodPathTri a b) (k : ℕ) :
    linkTri ι.toRingHom (p^d) (Fintype.card I) k (R.matrix _ N d) := by
  obtain ⟨c,hc⟩ := hc k
  obtain ⟨m,hm,hl,hb,hf⟩ := fixed_common R b (paint k I b c) d
  obtain ⟨B₁,h₁,_,⟨P⟩⟩ := (F.stackTri a k).model (ink (paint k I b c)) hc
  obtain ⟨B₂,h₂,_,⟨Q⟩⟩ := (F.spread (Fin (k+1))).model (ink (replicate (Fin (k+1)) b))
    (F.spread_residue b hn)
  obtain ⟨π,hπ,he⟩ := (F.stackFaceTri a k).projection (ink (paint k I b c)) (ink_period _ hf) P Q
  refine ⟨m,hm,(B₁ → ℂ_[p]),(B₂ → ℂ_[p]),inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,(neutral (F.stackTri a k)).matrix _ P (d*m),
    (neutral (F.spread (Fin (k+1)))).matrix _ Q (d*m),π,hπ,he,?_,?_⟩
  · intro s hs
    have ht := mat_spread b ι N Q R hd hm hs h hl hb
    rwa [Fintype.card_fin] at ht
  · intro s hs
    rw [← pow_mul,← mul_assoc]
    exact phased_traceTri F a b c (Nat.mul_pos hd hm) hs hf ι h2 ha P
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {F : Fan I S} {a : I → S} {d k : ℕ} (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (R : Spin F) (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B]
    (N : Model (F.D (ink b)) B)

theorem weight_modelTri (h2 : p=2) (hd : 1 ≤ d) (h : R.valid b (p^d))
    (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a)
    (hc : F.goodPathTri a b) :
    ‖ι (LinearMap.trace ℂ_[p] _ (R.matrix _ N d))‖ ≤
      Fintype.card B * Real.sqrt ((p^d:ℕ):ℝ) ^ Fintype.card I := by
  have ht := linked_boundTri ι.toRingHom (pow_pos (Fact.out : p.Prime).pos d)
    (R.stack_linkTri b ι N h2 hd h hn ha hc)
  rw [Module.finrank_pi] at ht
  exact ht

theorem weightTri (h2 : p=2) (hd : 1 ≤ d) {s : ℕ} (hs : 1 ≤ s) (h : R.valid b (p^(d*s)))
    (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a)
    (hc : F.goodPathTri a b) :
    ‖ι (R.phaseSum b hd hs h)‖ ≤
      F.bound * Real.sqrt ((p^(d*s):ℕ):ℝ) ^ Fintype.card I := by
  obtain ⟨B,hB,hsize,⟨N⟩⟩ := F.model _ hn
  rw [R.phase_norm b ι N hd hs h]
  exact (R.weight_modelTri b ι N h2 (Nat.mul_pos hd hs) h hn ha hc).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (by positivity))
end Spin

end

end Toric
end
end GammaProg.RH

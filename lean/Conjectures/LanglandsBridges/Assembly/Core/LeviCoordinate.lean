import Conjectures.LanglandsBridges.Assembly.Core.NormalizedComparison

open LiuSynthesis LiuAssembly
namespace LiuEisenstein
noncomputable section
variable {L F : Type} [Group L] [Group F] {J : Subgroup L} {N : Subgroup F}

structure Coordinate (J : Subgroup L) (N : Subgroup F) where
  inc : F →* L
  ev : L →* F
  retract : ∀ a, ev (inc a) = a
  inside : ∀ a ∈ N, inc a ∈ J
  extract : ∀ u ∈ J, ev u ∈ N
  away : ∀ u ∈ J, ∀ a, Commute ((inc (ev u))⁻¹ * u) (inc a)

namespace Coordinate
variable (C : Coordinate J N)

theorem liftReps {a : F} {n : ℕ} {b : Fin n → F} (h : Reps N a n b) :
    Reps J (C.inc a) n (fun i => C.inc (b i)) := by
  constructor
  · intro z
    constructor
    · intro hz
      obtain ⟨u,hu,k,hk,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz
      have he := C.extract u hu
      have hn : C.ev u * a ∈ DoubleCoset.doubleCoset a N N :=
        DoubleCoset.mem_doubleCoset.mpr ⟨_,he,1,N.one_mem,by simp⟩
      obtain ⟨i,hi⟩ := (h.1 _).mp hn
      refine ⟨i,?_⟩
      have hd := J.mul_mem (J.inv_mem (C.inside _ he)) hu
      have ht := J.mul_mem (J.mul_mem (C.inside _ hi) hd) hk
      rw [map_mul,map_inv,map_mul,mul_assoc _ (C.inc (C.ev u) * C.inc a),
        mul_assoc (C.inc (C.ev u)),← (C.away u hu a).eq,
        ← mul_assoc (C.inc (C.ev u)),mul_inv_cancel_left] at ht
      simpa only [mul_assoc] using ht
    · rintro ⟨i,hi⟩
      have hm := (h.1 (b i)).mpr ⟨i,by simp⟩
      obtain ⟨u,hu,k,hk,e⟩ := DoubleCoset.mem_doubleCoset.mp hm
      refine DoubleCoset.mem_doubleCoset.mpr
        ⟨_,C.inside _ hu,_,J.mul_mem (C.inside _ hk) hi,?_⟩
      rw [← mul_assoc,← map_mul,← map_mul,← e,mul_inv_cancel_left]
  · intro i j hij
    apply h.2
    simpa only [map_mul,map_inv,C.retract] using C.extract _ hij

variable {Y : Type} [CommGroup Y] (B : BorelData N Y) (t : Y →* ℂˣ)
    (hs : ∀ a, Small N a)

def scalar (a : F) : ℂ :=
  BorelData.eval t (B.polynomial a (hs a)) / ((partition N a (hs a)).n : ℂ)

theorem mean (φ : L → ℂ) (hf : ∀ u ∈ J, ∀ l, φ (l*u) = φ l) (a : F)
    (he : ∀ l, ∑ i, φ (l * C.inc ((partition N a (hs a)).b i)) =
      BorelData.eval t (B.polynomial a (hs a)) * φ l) :
    MeanEigen J φ (C.inc a) (scalar B t hs a) := by
  intro n b hb l
  have hr := C.liftReps (partition N a (hs a)).reps
  have hc : (n : ℂ) = (partition N a (hs a)).n := by
    simpa using sum_unique J (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) hb hr
  have h := sum_unique J (fun x => φ (l*x))
    (fun g u hu => by rw [← mul_assoc,hf u hu]) hb hr
  rw [h,he,hc,scalar,mul_div_cancel₀ _ (Partition.card_ne_zero N _)]

theorem principal (a : F) :
    MeanEigen J (fun l => B.vector t (C.ev l)) (C.inc a) (scalar B t hs a) := by
  apply C.mean B t hs
  · intro u hu l
    rw [map_mul,B.vector_right _ _ (C.extract _ hu)]
  · intro l
    simpa only [map_mul,C.retract] using B.action t a (hs a)
      (partition N a (hs a)).reps (C.ev l)

theorem coefficient {P : Type} [AddCommGroup P] [Module ℂ P]
    (π : Representation ℂ L P) (x : P) (ℓ : P →ₗ[ℂ] ℂ)
    (hx : ∀ u ∈ J, π u x = x)
    (sat : Spherical N id (fun a t => BorelData.eval t (B.polynomial a (hs a)))
      (fun a => π (C.inc a)) t) (a : F) :
    MeanEigen J (fun l => ℓ (π l x)) (C.inc a) (scalar B t hs a) := by
  apply C.mean B t hs
  · intro u hu l
    rw [map_mul,mul_apply_eq_comp,hx u hu]
  · intro l
    have e := sat x (fun u hu => hx _ (C.inside _ hu)) a _ _ (partition N a (hs a)).reps
    simpa only [map_mul,mul_apply_eq_comp,map_sum,map_smul,smul_eq_mul] using
      congrArg (fun y => ℓ (π l y)) e
end Coordinate
end
end LiuEisenstein
#print axioms LiuEisenstein.Coordinate.principal
#print axioms LiuEisenstein.Coordinate.coefficient

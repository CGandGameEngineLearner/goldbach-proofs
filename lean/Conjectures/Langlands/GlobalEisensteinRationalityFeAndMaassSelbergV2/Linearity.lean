import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.FiniteSections

namespace GlobalEis
noncomputable section
open scoped Classical
variable {G I : Type} {T : ℂ → ℂ} {Q : Polynomial ℂ} {h : G → ℤ}
  {lift : I → G → G} {tw : Family G} {w : G → ℂ}
  {J : G → Type} {move : ∀ g, J g → G}

def regular (Q : Polynomial ℂ) (h : G → ℤ) (lift : I → G → G) (tw : Family G)
    (f : G → ℂ) := ∀ x, Function.HasFiniteSupport (defect Q h lift tw f x)

def summableSlices (h : G → ℤ) (lift : I → G → G) (tw : Family G) (f : G → ℂ) :=
  ∀ x n, Summable (fun i : (fun i => h (lift i x)) ⁻¹' ({n} : Set ℤ) => tw f 0 (lift i.val x))

lemma slice_of_absolute {s : ℂ} {f : G → ℂ} (ht : T s ≠ 0)
    (fac : ∀ x, tw f s x = tw f 0 x * T s ^ h x)
    (hs : ∀ x, Summable (fun i => tw f s (lift i x))) :
    summableSlices h lift tw f := by
  intro x n
  let S := (fun i => h (lift i x)) ⁻¹' ({n} : Set ℤ)
  apply (((hs x).subtype (fun i => i ∈ S)).mul_right ((T s ^ n)⁻¹)).congr
  intro i
  have e : h (lift i.val x) = n := i.property
  dsimp only [Function.comp_apply]
  rw [fac,e,mul_inv_cancel_right₀ (zpow_ne_zero n ht)]

variable (fac : ∀ f x, tw f 0 x = w x * f x)

include fac in
lemma defect_zero (Q : Polynomial ℂ) (h : G → ℤ) (lift : I → G → G) (x : G) :
    defect Q h lift tw 0 x = 0 := by
  funext n
  simp [defect,convolve,shell,fac]

include fac in
lemma defect_combine (Q : Polynomial ℂ) {f g : G → ℂ}
    (hf : summableSlices h lift tw f) (hg : summableSlices h lift tw g)
    (c : ℂ) (x : G) :
    defect Q h lift tw (c • f + g) x =
      (fun _ => c) * defect Q h lift tw f x + defect Q h lift tw g x := by
  have htw (y : G) : tw (c • f + g) 0 y = c * tw f 0 y + tw g 0 y := by
    rw [fac,fac,fac,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have sh (n : ℤ) :
      shell (fun i => h (lift i x)) (fun i => tw (c • f + g) 0 (lift i x)) n =
      c * shell (fun i => h (lift i x)) (fun i => tw f 0 (lift i x)) n +
        shell (fun i => h (lift i x)) (fun i => tw g 0 (lift i x)) n := by
    unfold shell
    simp only [htw]
    rw [((hf x n).mul_left c).tsum_add (hg x n),tsum_mul_left]
  funext n
  simp only [defect,convolve,sh,Pi.add_apply,Pi.mul_apply,mul_add,Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  simp only [mul_left_comm c]

lemma extend_span {U : Submodule ℂ (G → ℂ)} {S : Finset (G → ℂ)} (gen : Submodule.span ℂ (S : Set (G → ℂ)) = U)
    (P : (G → ℂ) → Prop) (zero : P 0)
    (step : ∀ f ∈ U, ∀ g ∈ U, P f → P g → ∀ c : ℂ, P (c • f + g))
    (test : ∀ x ∈ S, P x) : ∀ f ∈ U, P f := by
  subst U
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x h => exact test x h
  | zero => exact zero
  | add x y hx hy px py => simpa using step x hx y hy px py 1
  | smul a x hx px => simpa using step x hx 0 (Submodule.zero_mem _) px zero a

include fac in
lemma extend_regular {U : Submodule ℂ (G → ℂ)} {S : Finset (G → ℂ)}
    (gen : Submodule.span ℂ (S : Set (G → ℂ)) = U)
    (sm : ∀ f ∈ U, summableSlices h lift tw f)
    (test : ∀ f ∈ S, regular Q h lift tw f) : ∀ f ∈ U, regular Q h lift tw f := by
  refine extend_span gen _ ?_ ?_ test
  · intro x
    rw [defect_zero fac]
    simp [Function.HasFiniteSupport]
  · intro f hf g hg rf rg c x
    rw [defect_combine fac Q (sm f hf) (sm g hg)]
    exact ((rf x).mul_right _).add (rg x)

include fac in
lemma continued_zero {s : ℂ} (hs : Q.eval (T s) ≠ 0) (h : G → ℤ) (lift : I → G → G) :
    continued T Q h lift tw 0 s = 0 := by
  funext x
  simp [continued,hs,defect_zero fac]

include fac in
theorem continued_combine {f g : G → ℂ}
    (hf : summableSlices h lift tw f) (hg : summableSlices h lift tw g)
    (rf : regular Q h lift tw f) (rg : regular Q h lift tw g)
    {s : ℂ} (hs : Q.eval (T s) ≠ 0) (c : ℂ) :
    continued T Q h lift tw (c • f + g) s =
      c • continued T Q h lift tw f s + continued T Q h lift tw g s := by
  funext x
  let z := fun n : ℤ => T s ^ n
  have h₁ : Summable fun n => defect Q h lift tw f x n * z n :=
    summable_of_hasFiniteSupport ((rf x).mul_left z)
  have h₂ : Summable fun n => defect Q h lift tw g x n * z n :=
    summable_of_hasFiniteSupport ((rg x).mul_left z)
  simp only [continued,ite_eq_right hs,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    defect_combine fac Q hf hg c,Pi.mul_apply,add_mul,mul_assoc]
  rw [((h₁.mul_left c).tsum_add h₂),tsum_mul_left]
  ring

lemma combine_mean {X : Type} (c : ℂ) (f g : X → ℂ) :
    mean (fun x => c * f x + g x) = c * mean f + mean g := by
  cases finite_or_infinite X with
  | inl fin =>
    let _ := Fintype.ofFinite X
    simp only [mean,tsum_fintype,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  | inr inf => simp [mean,Nat.card_eq_zero_of_infinite]

lemma recovery_combine {E : Family G} {f g : G → ℂ} {s : ℂ} {c : ℂ}
    (he : E (c • f + g) s = c • E f s + E g s) :
    recover T h move w E (c • f + g) s =
      c • recover T h move w E f s + recover T h move w E g s := by
  funext x
  simp only [recover,he,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [combine_mean c (fun j => E f s (move x j)) (fun j => E g s (move x j))]
  ring

def Reflected (T : ℂ → ℂ) (Q : Polynomial ℂ) (E B : Family G)
    (V : Submodule ℂ (G → ℂ)) (f : G → ℂ) : Prop :=
  ∀ s, Q.eval (T s) ≠ 0 → Q.eval (T (-s)) ≠ 0 → B f s ∈ V ∧ E (B f s) (-s) = E f s

include fac in
theorem extend_reflection {U V : Submodule ℂ (G → ℂ)} {S : Finset (G → ℂ)}
    (gen : Submodule.span ℂ (S : Set (G → ℂ)) = U)
    (sm : ∀ f ∈ U, summableSlices h lift tw f)
    (sm' : ∀ f ∈ V, summableSlices h lift tw f)
    (reg : ∀ f ∈ U, regular Q h lift tw f) (reg' : ∀ f ∈ V, regular Q h lift tw f) :
    let E := continued T Q h lift tw
    let B := recover T h move w E
    (∀ f ∈ S, Reflected T Q E B V f) → ∀ f ∈ U, Reflected T Q E B V f := by
  intro E B test
  refine extend_span gen _ ?_ ?_ test
  · intro s hs hs'
    have ez : E 0 s = 0 := continued_zero fac hs h lift
    have bz : B 0 s = 0 := by
      funext x
      simp [B,recover,ez,mean]
    rw [bz,ez]
    exact ⟨V.zero_mem,continued_zero fac hs' h lift⟩
  · intro f hf g hg rf rg c s hs hs'
    obtain ⟨bf,ef⟩ := rf s hs hs'
    obtain ⟨bg,eg⟩ := rg s hs hs'
    have he : E (c • f + g) s = c • E f s + E g s :=
      continued_combine fac (sm f hf) (sm g hg) (reg f hf) (reg g hg) hs c
    have hb : B (c • f + g) s = c • B f s + B g s := recovery_combine he
    have he' : E (c • B f s + B g s) (-s) = c • E (B f s) (-s) + E (B g s) (-s) :=
      continued_combine fac (sm' _ bf) (sm' _ bg) (reg' _ bf) (reg' _ bg) hs' c
    rw [hb,he,he',ef,eg]
    exact ⟨V.add_mem (V.smul_mem c bf) bg,rfl⟩
end
end GlobalEis

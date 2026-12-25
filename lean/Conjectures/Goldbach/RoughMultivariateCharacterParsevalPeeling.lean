import Mathlib
open Finset
private theorem unit_ortho {g:ℕ} [NeZero g] (χ ψ:DirichletCharacter ℂ g) :
    (∑ x∈(univ:Finset (ZMod g)).filter IsUnit,χ x*star (ψ x))=if χ=ψ then (g.totient:ℂ) else 0 := by
  classical
  rw [sum_filter]
  have H (x:ZMod g) : (if IsUnit x then χ x*star (ψ x) else 0)=(χ*ψ⁻¹) x := by
    rw [MulChar.mul_apply,←MulChar.star_apply']
    split_ifs with h
    · rfl
    · rw [MulChar.map_nonunit _ h,zero_mul]
  simp_rw [H]
  by_cases h:χ=ψ
  · rw [h,mul_inv_cancel,ite_eq_left rfl,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]
  · rw [ite_eq_right h,MulChar.sum_eq_zero_of_ne_one (fun he=>h (mul_inv_eq_one.mp he))]
private theorem char_parseval_local {g:ℕ} [NeZero g] (f:DirichletCharacter ℂ g→ℂ) :
    (∑ x∈(univ:Finset (ZMod g)).filter IsUnit,‖∑ χ:DirichletCharacter ℂ g,f χ*χ x‖^2)=
      (g.totient:ℝ)*∑ χ:DirichletCharacter ℂ g,‖f χ‖^2 := by
  classical
  have H : (∑ x∈(univ:Finset (ZMod g)).filter IsUnit,((‖∑ χ:DirichletCharacter ℂ g,f χ*χ x‖^2:ℝ):ℂ))=
      (g.totient:ℂ)*∑ χ:DirichletCharacter ℂ g,((‖f χ‖^2:ℝ):ℂ) := by
    have E (x:ZMod g) : ((‖∑ χ:DirichletCharacter ℂ g,f χ*χ x‖^2:ℝ):ℂ) =
       ∑ χ:DirichletCharacter ℂ g,∑ ψ:DirichletCharacter ℂ g,
          (f χ*star (f ψ))*(χ x*star (ψ x)) := by
      rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
      simp only [map_sum,map_mul,mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl;intro χ _
      apply sum_congr rfl;intro ψ _
      change _ = (f χ*starRingEnd ℂ (f ψ))*(χ x*starRingEnd ℂ (ψ x))
      ring
    simp_rw [E]
    rw [sum_comm]
    apply Eq.trans (sum_congr rfl (fun χ _=>sum_comm))
    simp_rw [←mul_sum,unit_ortho]
    rw [mul_sum]
    apply sum_congr rfl;intro χ _
    rw [sum_eq_single χ]
    · simp only [ite_true]
      change f χ*starRingEnd ℂ (f χ)*_=_
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]
    · intro ψ _ h; simp [Ne.symm h]
    · simp
  have R:=congrArg Complex.re H
  simpa only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using R

theorem Conjectures.Goldbach.RoughMultivariateCharacterParsevalPeeling : (by
  classical
  exact
    (∀ (g : ℕ) [NeZero g], 1 ≤ g →
      ∀ (K : Finset ℕ) (u v : ℕ → DirichletCharacter ℂ g → ℂ),
        let Ug : Finset (ZMod g) := (Finset.univ : Finset (ZMod g)).filter IsUnit
        let uhat : ℕ → ZMod g → ℂ := fun k x =>
          ∑ χ : DirichletCharacter ℂ g, u k χ * χ x
        let vhat : ℕ → ZMod g → ℂ := fun k x =>
          ∑ χ : DirichletCharacter ℂ g, v k χ * χ x
        let conv : DirichletCharacter ℂ g → ℂ := fun ψ =>
          ∑ k ∈ K, ∑ χ₁ : DirichletCharacter ℂ g, ∑ χ₂ : DirichletCharacter ℂ g,
            if χ₁ * χ₂ = ψ then u k χ₁ * v k χ₂ else 0
        ((∑ ψ : DirichletCharacter ℂ g, ‖conv ψ‖ ^ 2) =
          (1 / (Nat.totient g : ℝ)) *
            ∑ x ∈ Ug, ‖∑ k ∈ K, uhat k x * vhat k x‖ ^ 2) ∧
        (∀ M : ℝ, 0 ≤ M →
          (∀ x ∈ Ug, ∑ k ∈ K, ‖uhat k x‖ ^ 2 ≤ M) →
          ∑ ψ : DirichletCharacter ℂ g, ‖conv ψ‖ ^ 2 ≤
            M * ∑ k ∈ K, ∑ χ : DirichletCharacter ℂ g, ‖v k χ‖ ^ 2)) ∧
    (∀ (G : Finset ℕ) (V : ℕ → ℕ → ℝ) (M_inf M_tot : ℝ),
      (∀ g ∈ G, 1 ≤ g) →
      (∀ g ∈ G, ∀ x ∈ (Finset.range g).filter (fun x => Nat.Coprime x g), 0 ≤ V g x) →
      0 ≤ M_inf → 0 ≤ M_tot →
      (∀ g ∈ G, ∀ x ∈ (Finset.range g).filter (fun x => Nat.Coprime x g), V g x ≤ M_inf) →
      (∑ g ∈ G, (1 / (Nat.totient g : ℝ)) *
        ∑ x ∈ (Finset.range g).filter (fun x => Nat.Coprime x g), V g x ≤ M_tot) →
      ∑ g ∈ G, (1 / (Nat.totient g : ℝ)) *
        ∑ x ∈ (Finset.range g).filter (fun x => Nat.Coprime x g), (V g x) ^ 2 ≤
        M_inf * M_tot)) := by
  classical
  constructor
  · intro g _ hg K u v
    dsimp only
    let U := (univ:Finset (ZMod g)).filter IsUnit
    let uh (k:ℕ) (x:ZMod g):=∑ χ:DirichletCharacter ℂ g,u k χ*χ x
    let vh (k:ℕ) (x:ZMod g):=∑ χ:DirichletCharacter ℂ g,v k χ*χ x
    let cv (ψ:DirichletCharacter ℂ g):=∑ k∈K,∑ χ:DirichletCharacter ℂ g,∑ ξ:DirichletCharacter ℂ g,if χ*ξ=ψ then u k χ*v k ξ else 0
    have H (x:ZMod g) : (∑ ψ:DirichletCharacter ℂ g,cv ψ*ψ x)=∑ k∈K,uh k x*vh k x := by
      unfold cv uh vh
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl;intro k _
      rw [sum_comm]
      apply sum_congr rfl;intro χ _
      rw [sum_comm,mul_sum]
      apply sum_congr rfl;intro ξ _
      -- regroup right-side sums before this point
      simp_rw [ite_mul,zero_mul]; simp [MulChar.mul_apply]; ring
    have eq : (∑ ψ:DirichletCharacter ℂ g,‖cv ψ‖^2)=(1/(g.totient:ℝ))*∑ x∈U,‖∑ k∈K,uh k x*vh k x‖^2 := by
      have P:=char_parseval_local cv
      simp_rw [H] at P
      change (∑ x∈U,‖∑ k∈K,uh k x*vh k x‖^2) = _ at P
      rw [P,←mul_assoc]
      have h : (g.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0<g)).ne'
      field_simp
    refine ⟨eq,?_⟩
    intro M hM hm
    change (∑ ψ:DirichletCharacter ℂ g,‖cv ψ‖^2) ≤ _
    rw [eq]
    have point (x:ZMod g) (hx:x∈U) : ‖∑ k∈K,uh k x*vh k x‖^2 ≤ M*∑ k∈K,‖vh k x‖^2 := by
      have T:=norm_sum_le K (fun k=>uh k x*vh k x)
      simp only [norm_mul] at T
      have C:=sum_mul_sq_le_sq_mul_sq K (fun k=>‖uh k x‖) (fun k=>‖vh k x‖)
      exact ((pow_le_pow_left₀ (norm_nonneg _) T 2).trans C).trans (mul_le_mul_of_nonneg_right (hm x hx) (by positivity))
    calc
      _ ≤ (1/(g.totient:ℝ))*∑ x∈U,M*∑ k∈K,‖vh k x‖^2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum point) (by positivity)
      _ = _ := by
        simp_rw [←mul_sum]
        rw [sum_comm]
        have P (k:ℕ) : ∑ x∈U,‖vh k x‖^2=(g.totient:ℝ)*∑ χ:DirichletCharacter ℂ g,‖v k χ‖^2 := char_parseval_local (v k)
        simp_rw [P,←mul_sum]
        have h : (g.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0<g)).ne'
        field_simp
  · intro G V M N hg hv hM hN hVm ht
    calc
      _ ≤ ∑ g∈G,(1/(g.totient:ℝ))*∑ x∈(range g).filter (fun x=>x.Coprime g),M*V g x := by
        apply sum_le_sum;intro g hgi
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply sum_le_sum;intro x hx
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (hVm g hgi x hx) (hv g hgi x hx)
      _ = M*∑ g∈G,(1/(g.totient:ℝ))*∑ x∈(range g).filter (fun x=>x.Coprime g),V g x := by
        simp_rw [←mul_sum];rw [mul_sum];apply sum_congr rfl;intro g _;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hM

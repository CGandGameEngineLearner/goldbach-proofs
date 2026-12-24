import Mathlib
import Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals
import Conjectures.SierksmaTverberg.CommonRootJoinAndGrowthRate
import Conjectures.SierksmaTverberg.SarkariaTverbergAndKflatExtension

open Filter
open scoped Topology

theorem Conjectures.SierksmaTverberg.WaveThreeGrowthAndCoplanarAssembly : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let TverbergMin : (ℕ → ℕ → ℕ) :=
    fun d r =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d r P = m}
  let HasKFlatSubset :
      (∀ (d r k : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → Prop) :=
    fun d r k P =>
      ∃ (e : Fin ((r - 1) * (k + 1) + 1) ↪ Fin ((r - 1) * (d + 1) + 1))
        (φ : (Fin k → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
        (P0 : Fin ((r - 1) * (k + 1) + 1) → (Fin k → ℝ)),
        ∀ i : Fin ((r - 1) * (k + 1) + 1), P (e i) = φ (P0 i)
  let FullConjecture : Prop :=
    ∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
      ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        (r - 1).factorial ^ d ≤ TverbergCount d r P
  let BBComposite : Prop :=
    ∀ (d r k p α s : ℕ), 1 ≤ d → 3 ≤ r → Nat.Prime p → 1 ≤ α → 1 ≤ k →
      r = k * p ^ α + s → 2 * s ≤ r - 1 →
      ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        p ^ α * (p ^ α) ^ (((r - 1 - 2 * s) * (d + 1) + 1) / 2) ≤
          (α + 1) ^ (((r - 1 - 2 * s) * (d + 1) + 1) / 2) *
          r.factorial * TverbergCount d r P
  let LSUniform : Prop :=
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
        ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
          (r - 1).factorial ^ d ≤ A ^ ((r - 1) * (d + 1)) * TverbergCount d r P
  let CorreiaFour : Prop :=
    ∀ (d : ℕ), 1 ≤ d →
      ∀ P : Fin (3 * (d + 1) + 1) → (Fin d → ℝ),
        2 ^ ((d + 1) + ((d + 1) + 1) / 2) ≤ 6 * TverbergCount d 4 P
  exact
    (CorreiaFour →
      (∀ P : Fin 13 → (Fin 3 → ℝ), HasKFlatSubset 3 4 2 P → 216 ≤ TverbergCount 3 4 P) ∧
      (∀ (d : ℕ), 3 ≤ d →
        ∀ P : Fin ((4 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          HasKFlatSubset d 4 2 P → 6 ^ d ≤ TverbergCount d 4 P) ∧
      (∀ (d : ℕ), 5 ≤ d →
        ∀ P : Fin ((4 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          HasKFlatSubset d 4 3 P → 6 ^ d ≤ TverbergCount d 4 P)) ∧
    (CorreiaFour →
      6 ≤ TverbergMin 2 4 ∧ 11 ≤ TverbergMin 3 4 ∧
      43 ≤ TverbergMin 4 4 ∧ 86 ≤ TverbergMin 5 4 ∧
      (∀ (d : ℕ), 3 ≤ d →
        ∀ P : Fin ((4 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          HasKFlatSubset d 4 3 P → 4 ^ (3 * (d - 3)) * 11 ≤ TverbergCount d 4 P)) ∧
    (BBComposite →
      11 ≤ TverbergMin 4 6 ∧ 27 ≤ TverbergMin 5 6 ∧
      1959 ≤ TverbergMin 4 10 ∧ 487062 ≤ TverbergMin 3 12) ∧
    (LSUniform →
      ∃ A : ℕ, 1 ≤ A ∧
        ∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
          (r - 1).factorial ^ d ≤ A ^ ((r - 1) * (d + 1)) * TverbergMin d r ∧
          TverbergMin d r ≤ (r - 1).factorial ^ d) ∧
    (CorreiaFour →
      Real.sqrt 8 ≤
        Filter.liminf (fun d : ℕ => (TverbergMin d 4 : ℝ) ^ (1 / (d : ℝ))) Filter.atTop ∧
      Filter.liminf (fun d : ℕ => (TverbergMin d 4 : ℝ) ^ (1 / (d : ℝ))) Filter.atTop ≤ 6) ∧
    ((∀ (c : ℝ), 0 < c → c < 1 → ∀ (r : ℕ), 2 ≤ r →
        ∃ d0 : ℕ, ∀ (d : ℕ), d0 ≤ d →
          c ^ d * ((r - 1).factorial : ℝ) ^ d ≤ (TverbergMin d r : ℝ)) ↔
      FullConjecture)) := by
  classical
  have foundations := Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals
  have extend := Conjectures.SierksmaTverberg.SarkariaTverbergAndKflatExtension
  have growth := Conjectures.SierksmaTverberg.CommonRootJoinAndGrowthRate
  intro valid count minimum flat full bb ls correia
  have minLower (d r a : ℕ)
      (ha : ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), a  ≤  count d r P) :
      a  ≤  minimum d r := by
    refine le_csInf ⟨_, fun _ => 0, rfl⟩ ?_
    rintro m ⟨P,rfl⟩
    exact ha P
  have minLe (d r : ℕ) (P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) :
      minimum d r  ≤  count d r P := by
    exact Nat.sInf_le ⟨P,rfl⟩
  have minAttain (d r : ℕ) :
      ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), count d r P = minimum d r :=
    Nat.sInf_mem (s:={m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), count d r P = m})
      ⟨_,fun _ => 0,rfl⟩
  have minUpper (d r : ℕ) (hd : 1  ≤  d) (hr : 2  ≤  r) :
      minimum d r  ≤  (r - 1).factorial ^ d := (foundations.2.2.2.2.2.1 d r hd hr).2
  have lift (d r k : ℕ) (hd : 1  ≤  d) (hr : 2  ≤  r) (hk : k  ≤  d)
      (P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) (h : flat d r k P) :
      r ^ ((r - 1) * (d - k)) * minimum k r  ≤  count d r P :=
    extend.2.2.1 d r k hd hr hk P h
  have corrMin (h : correia) (d : ℕ) (hd : 1  ≤  d) :
      2 ^ ((d + 1) + ((d + 1) + 1) / 2)  ≤  6 * minimum d 4 := by
    obtain ⟨P,E⟩:=minAttain d 4
    rw [←E]
    exact h d hd P
  have b2 (h : correia):6 ≤ minimum 2 4 := by
    have T:=corrMin h 2 (by decide)
    norm_num at T
    omega
  have b3 (h : correia):11 ≤ minimum 3 4 := by
    have T:=corrMin h 3 (by decide)
    norm_num at T
    omega
  have b4 (h : correia):43 ≤ minimum 4 4 := by
    have T:=corrMin h 4 (by decide)
    norm_num at T
    omega
  have b5 (h : correia):86 ≤ minimum 5 4 := by
    have T:=corrMin h 5 (by decide)
    norm_num at T
    omega
  have powerLift (d k b m : ℕ) (hk:k ≤ b) (hb:b ≤ d) (H:6^b ≤ 64^(b-k)*m) :
      6^d ≤ 4^(3*(d-k))*m := by
    calc
      6^d = 6^b*6^(d-b) := by rw [←pow_add,Nat.add_sub_of_le hb]
      _  ≤  (64^(b-k)*m)*64^(d-b) := Nat.mul_le_mul H (Nat.pow_le_pow_left (by decide) _)
      _ = 4^(3*(d-k))*m := by
        rw [pow_mul,show d-k=(b-k)+(d-b) by omega,pow_add]
        ring
  have flat2 (h : correia) (d : ℕ) (hd : 3 ≤ d)
      (P : Fin ((4-1)*(d+1)+1) → (Fin d → ℝ)) (hp:flat d 4 2 P):6^d ≤ count d 4 P := by
    have L:=lift d 4 2 (by omega) (by decide) (by omega) P hp
    exact (powerLift d 2 3 6 (by decide) hd (by decide)).trans
      ((Nat.mul_le_mul_left _ (b2 h)).trans L)
  have flat3 (h : correia) (d : ℕ) (hd : 5 ≤ d)
      (P : Fin ((4-1)*(d+1)+1) → (Fin d → ℝ)) (hp:flat d 4 3 P):6^d ≤ count d 4 P := by
    have L:=lift d 4 3 (by omega) (by decide) (by omega) P hp
    exact (powerLift d 3 5 11 (by decide) hd (by decide)).trans
      ((Nat.mul_le_mul_left _ (b3 h)).trans L)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h
    exact ⟨fun P hp=>flat2 h 3 (by decide) P hp,flat2 h,flat3 h⟩
  · intro h
    refine ⟨b2 h,b3 h,b4 h,b5 h,?_⟩
    intro d hd P hp
    exact (Nat.mul_le_mul_left _ (b3 h)).trans (lift d 4 3 (by omega) (by decide) hd P hp)
  · intro h
    refine ⟨minLower 4 6 11 ?_,minLower 5 6 27 ?_,minLower 4 10 1959 ?_,minLower 3 12 487062 ?_⟩
    · intro P
      have T:=h 4 6 1 5 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) P
      norm_num at T
      omega
    · intro P
      have T:=h 5 6 1 5 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) P
      norm_num at T
      omega
    · intro P
      have T:=h 4 10 2 5 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) P
      norm_num at T
      omega
    · intro P
      have T:=h 3 12 1 11 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) P
      norm_num at T
      omega
  · rintro ⟨a,A,h⟩
    refine ⟨a,A,?_⟩
    intro d r hd hr
    obtain ⟨P,E⟩:=minAttain d r
    exact ⟨E ▸ h d r hd hr P,minUpper d r hd hr⟩
  · intro h
    let g (d : ℕ) : ℝ := (minimum d 4 : ℝ) ^ (1 / (d : ℝ))
    have ge0 : ∀ d,0 ≤ g d := fun d=>Real.rpow_nonneg (by positivity) _
    have eventualD : ∀ᶠ d : ℕ in atTop,1 ≤ d := eventually_ge_atTop 1
    have gUpper : ∀ᶠ d : ℕ in atTop,g d ≤ 6 := by
      filter_upwards [eventualD] with d hd
      have D:(d:ℝ)>0:=by exact_mod_cast (by omega:0<d)
      have M:(minimum d 4:ℝ)  ≤  (6:ℝ)^d := by
        exact_mod_cast (minUpper d 4 hd (by decide))
      have R:=Real.rpow_le_rpow (by positivity : 0 ≤ (minimum d 4:ℝ)) M (by positivity : 0 ≤ 1/(d:ℝ))
      change (minimum d 4:ℝ)^(1/(d:ℝ)) ≤ 6
      calc
        _  ≤  ((6:ℝ)^d)^(1/(d:ℝ)) := R
        _ = 6 := by rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0 ≤ (6:ℝ))]
                    simp [D.ne']
    have bBelow:Filter.IsBoundedUnder (· ≥ ·) atTop g := ⟨0, (show ∀ᶠ d:ℕ in atTop,0 ≤ g d from Filter.Eventually.of_forall ge0)⟩
    have bAbove:Filter.IsBoundedUnder (· ≤ ·) atTop g := ⟨6,gUpper⟩
    have raw (d : ℕ) (hd:1 ≤ d): 8^d ≤ 36*(minimum d 4)^2 := by
      have T:=corrMin h d hd
      have E:3*d ≤ 2*((d+1)+((d+1)+1)/2):=by omega
      calc
        8^d = 2^(3*d) := by rw [pow_mul];rfl
        _  ≤  2^(2*((d+1)+((d+1)+1)/2)) := Nat.pow_le_pow_right (by decide) E
        _ = (2^((d+1)+((d+1)+1)/2))^2 := by rw [←pow_mul,Nat.mul_comm]
        _  ≤  (6*minimum d 4)^2 := Nat.pow_le_pow_left T _
        _ = 36*(minimum d 4)^2 := by ring
    let lower (d:ℕ):ℝ:=Real.sqrt 8 / (6:ℝ)^(1/(d:ℝ))
    have lowerBound : ∀ᶠ d : ℕ in atTop,lower d ≤ g d := by
      filter_upwards [eventualD] with d hd
      have D:(d:ℝ)>0:=by exact_mod_cast (by omega:0<d)
      have T:(8:ℝ)^d ≤ 36*(minimum d 4:ℝ)^2:=by exact_mod_cast raw d hd
      have E:=Real.rpow_le_rpow (by positivity : 0 ≤ (8:ℝ)^d) T (by positivity : 0 ≤ 1/(2*(d:ℝ)))
      have lhs : ((8:ℝ)^d)^(1/(2*(d:ℝ)))=Real.sqrt 8 := by
        rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0 ≤ (8:ℝ)),Real.sqrt_eq_rpow]
        congr 1
        field_simp
      have sq (a:ℝ)(ha:0 ≤ a) : (a^2)^(1/(2*(d:ℝ)))=a^(1/(d:ℝ)) := by
        rw [←Real.rpow_natCast,←Real.rpow_mul ha]
        congr 1
        push_cast
        field_simp
      have rhs : (36*(minimum d 4:ℝ)^2)^(1/(2*(d:ℝ)))=(6:ℝ)^(1/(d:ℝ))*g d := by
        rw [show (36:ℝ)=6^2 by norm_num,Real.mul_rpow (by positivity) (by positivity),sq _ (by positivity),sq _ (by positivity)]
      rw [lhs,rhs] at E
      change Real.sqrt 8 / (6:ℝ)^(1/(d:ℝ))  ≤  g d
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr (by simpa [mul_comm] using E)
    have lowerLim : Tendsto lower atTop (𝓝 (Real.sqrt 8)) := by
      have t : Tendsto (fun d : ℕ => (6:ℝ)^(1/(d:ℝ))) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x:=(6:ℝ))).rpow tendsto_one_div_atTop_nhds_zero_nat (.inl (by norm_num))
      have T := (tendsto_const_nhds (x:=Real.sqrt 8)).div t (by norm_num)
      rw [div_one] at T
      exact T
    have lBound : Filter.IsBoundedUnder (· ≥ ·) atTop lower :=
      ⟨0,(show ∀ᶠ d:ℕ in atTop,0 ≤ lower d from Filter.Eventually.of_forall (fun d=>by unfold lower;positivity))⟩
    change Real.sqrt 8 ≤ Filter.liminf g atTop∧Filter.liminf g atTop ≤ 6
    refine ⟨?_,liminf_le_of_frequently_le gUpper.frequently bBelow⟩
    rw [←lowerLim.liminf_eq]
    exact liminf_le_liminf lowerBound lBound (bAbove.isCoboundedUnder_flip)
  · constructor
    · intro hyp d r hd hr P
      have J:∀d:ℕ,1 ≤ d→(r-1).factorial^d ≤ minimum d r :=
        (growth.2.2.2 r hr).mpr (by
          intro c hc hc' D0
          obtain ⟨d0,H⟩:=hyp c hc hc' r hr
          exact ⟨max d0 D0,le_max_right _ _,H _ (le_max_left _ _)⟩)
      exact (J d hd).trans (minLe d r P)
    · intro H c hc hc' r hr
      refine ⟨1,?_⟩
      intro d hd
      have low:=minLower d r ((r-1).factorial^d) (H d r hd hr)
      have C:c^d ≤ 1:=pow_le_one₀ hc.le hc'.le
      calc
        _  ≤  1 * ((r-1).factorial:ℝ)^d := mul_le_mul_of_nonneg_right C (by positivity)
        _  ≤  _ := by rw [one_mul];exact_mod_cast low

import Conjectures.LanglandsBridges.Assembly.RowBudget

/-!
Separate geometric depth (used once to give the seed a gap) from analytic
chamber depth. The group arguments need not lie in any fixed compact set.
-/
namespace LiuEisenstein.RowBudget
open Matrix

variable {G I V : Type} [Group G] {F : V → Type} [∀ v, Field (F v)] {m : ℕ}

/-- Every group argument has a finite two-sided cost independent of the row.
Seed and other rows are normalized by the same pivots before both evaluations. -/
theorem moveRows (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
    (R : ∀ v, G →* Matrix (Fin m) (Fin m) (F v))
    (poles : ∀ g, ∃ E : V →₀ ℕ, ∀ v j k, -(E v : ℤ) ≤ ν v (R v g j k))
    (w : I → ∀ v, Fin m → F v) (g₀ : G) (L₀ : I → V →₀ ℤ)
    (atSeed : ∀ i v, MinAt (ν v) (w i v ᵥ* R v g₀) (L₀ i v)) :
    ∀ g : G, ∃ (E : V →₀ ℕ) (L : I → V →₀ ℤ),
      (∀ i v, MinAt (ν v) (w i v ᵥ* R v g) (L i v)) ∧
      (∀ i v, |L i v - L₀ i v| ≤ E v) ∧
      (∀ i, |total (L i) - total (L₀ i)| ≤ cost E) ∧
      (g = g₀ → E = 0 ∧ L = L₀) := by
  classical
  intro g
  by_cases same : g = g₀
  · subst g
    exact ⟨0,L₀,atSeed,by simp,by simp,fun _ => ⟨rfl,rfl⟩⟩
  let a := g₀⁻¹ * g
  obtain ⟨E₁,h₁⟩ := poles a
  obtain ⟨E₂,h₂⟩ := poles a⁻¹
  let E := E₁ + E₂
  have bound (v j k) : -(E v : ℤ) ≤ ν v (R v a j k) ∧ -(E v : ℤ) ≤ ν v (R v a⁻¹ j k) := by
    simp only [E,Finsupp.add_apply,Nat.cast_add]
    have := h₁ v j k
    have := h₂ v j k
    omega
  have hAB (v) : R v a * R v a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  choose L hL hloc htot using fun i => changeArgument ν laws
    (fun v => w i v ᵥ* R v g₀) (L₀ i) (atSeed i) (fun v => R v a) (fun v => R v a⁻¹) hAB E bound
  refine ⟨E,L,?_,hloc,htot,fun h => (same h).elim⟩
  intro i v
  simpa only [vecMul_vecMul, ← map_mul, a, mul_inv_cancel_left] using hL i v

/-- The bounded compact factor contributes at most κ to one total degree.
`c` is the row eigencharacter and `unit` the compact-factor row. No division
or order comparison at zero entries is used. -/
theorem compactFactor (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
    (c : ∀ v, F v) (hc : ∀ v, c v ≠ 0) (D L : V →₀ ℤ) (E : V →₀ ℕ)
    (ord : ∀ v, ν v (c v) = D v)
    (row : ∀ v, Fin m → F v) (k : Fin m)
    (A B : ∀ v, Matrix (Fin m) (Fin m) (F v)) (hAB : ∀ v, A v * B v = 1)
    (bound : ∀ v i j, -(E v : ℤ) ≤ ν v (A v i j) ∧ -(E v : ℤ) ≤ ν v (B v i j))
    (formula : ∀ v j, row v j = c v * A v k j)
    (hL : ∀ v, MinAt (ν v) (row v) (L v)) :
    |total L - total D| ≤ cost E := by
  apply total_compare (L' := L) (L := D) (E := E)
  intro v
  let x : Fin m → F v := fun j => if j = k then c v else 0
  have hx : MinAt (ν v) x (D v) := by
    refine ⟨⟨k,by simp [x,hc v], by simp [x,ord]⟩,?_⟩
    intro j hj
    by_cases h : j = k
    · simp [x,h,ord]
    · exact (hj (by simp [x,h])).elim
  have heq : x ᵥ* A v = row v := by
    funext j
    simp [vecMul_apply_eq_sum,x,formula v j,ite_mul]
  obtain ⟨l,hl,le⟩ := minAt_mul_compare (laws v) hx (A v) (B v) (hAB v) (E v) (bound v)
  rw [heq] at hl
  rwa [← (hl.unique (hL v))]

omit [Group G] in
/-- A strict geometric gap is used only at the seed. At every supported cell
we obtain the *same* slope 1/2; the intercept vanishes at g₀. The auxiliary
weight is minus the degree of the right line character. At the height-zero
seed this weight is compared with itself, not merely up to 2κ. -/
theorem halfSlope (g₀ : G) (i₀ : I) (κ : ℕ) (L : G → I → ℤ)
    (C : G → ℕ) (W : G → I → ℤ) (support : G → I → Prop)
    (seed : support g₀ i₀)
    (move : ∀ g i, |L g i - L g₀ i| ≤ C g)
    (compact : ∀ g i, support g i → |W g i + L g i| ≤ κ)
    (gap : ∀ i, i ≠ i₀ → 4 * (κ : ℤ) ≤ L g₀ i₀ - L g₀ i) :
    let h := fun i => (L g₀ i₀ - L g₀ i).toNat
    ∃ loss : G → ℕ, loss g₀ = 0 ∧ (∀ g, loss g ≤ C g + 2 * κ) ∧
      (∀ g i, support g i → (h i : ℤ) - 2 * loss g ≤ 2 * (W g i - W g₀ i₀)) ∧
      (∀ g i, support g i → (h i : ℝ) / 2 - loss g ≤ (W g i : ℝ) - W g₀ i₀) := by
  classical
  intro h
  let loss := fun g => if g = g₀ then 0 else C g + 2 * κ
  have core (g i) (hi : support g i) : (h i : ℤ) - 2 * loss g ≤ 2 * (W g i - W g₀ i₀) := by
    have a := abs_le.mp (compact g₀ i₀ seed)
    have b := abs_le.mp (compact g i hi)
    have c := abs_le.mp (move g i)
    by_cases hg : g = g₀
    · subst g
      simp only [loss, ite_true, h]
      by_cases he : i = i₀
      · subst i; simp
      · have := gap i he; omega
    · simp only [loss, ite_eq_right hg, h]
      by_cases he : i = i₀
      · subst i; omega
      · have := gap i he; omega
  refine ⟨loss,by simp [loss],fun g => by unfold loss; split <;> omega,core,?_⟩
  intro g i hi
  have hh : (h i : ℝ) - 2 * (loss g : ℝ) ≤ 2 * ((W g i : ℝ) - (W g₀ i₀ : ℝ)) := by
    exact_mod_cast core g i hi
  linarith

/-- From matrix bounds to a chamber-weight estimate. The fixed minimum divisor
is supplied only at g₀. A local scalar-times-compact row is required only
where the section is supported. No compact representative needs to be chosen
globally, nor is a uniform pole bound on all right translates assumed. -/
theorem uniformChamberSlope (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
    (R : ∀ v, G →* Matrix (Fin m) (Fin m) (F v))
    (poles : ∀ g, ∃ E : V →₀ ℕ, ∀ v j k, -(E v : ℤ) ≤ ν v (R v g j k))
    (w : I → ∀ v, Fin m → F v) (g₀ : G) (i₀ : I) (L₀ : I → V →₀ ℤ)
    (atSeed : ∀ i v, MinAt (ν v) (w i v ᵥ* R v g₀) (L₀ i v))
    (K : Subgroup G) (E : V →₀ ℕ) (k : Fin m)
    (compact : ∀ u ∈ K, ∀ v i j, -(E v : ℤ) ≤ ν v (R v u i j))
    (W : G → I → ℤ) (support : G → I → Prop) (seed : support g₀ i₀)
    (fact : ∀ g i, support g i → ∃ (u : G) (c : ∀ v, F v) (D : V →₀ ℤ), u ∈ K ∧
      (∀ v, c v ≠ 0) ∧ (∀ v, ν v (c v) = D v) ∧ W g i = -total D ∧
      ∀ v j, (w i v ᵥ* R v g) j = c v * R v u k j)
    (gap : ∀ i, i ≠ i₀ → 4 * (cost E : ℤ) ≤ total (L₀ i₀) - total (L₀ i)) :
    let h := fun i => (total (L₀ i₀) - total (L₀ i)).toNat
    ∃ loss : G → ℕ, loss g₀ = 0 ∧ ∀ g i, support g i →
      (h i : ℝ) / 2 - loss g ≤ (W g i : ℝ) - W g₀ i₀ := by
  classical
  intro h
  choose B L hL _hbudget htotal hsame using moveRows ν laws R poles w g₀ L₀ atSeed
  have init : L g₀ = L₀ := (hsame g₀ rfl).2
  have hmove : ∀ g i, |total (L g i) - total (L g₀ i)| ≤ cost (B g) := by
    intro g i
    rw [init]; exact htotal g i
  have hcmp (g i) (hi : support g i) : |W g i + total (L g i)| ≤ cost E := by
    obtain ⟨u,c,D,hu,hc,hD,hW,f⟩ := fact g i hi
    rw [hW, add_comm, ← sub_eq_add_neg]
    exact compactFactor ν laws c hc D (L g i) E hD (fun v => w i v ᵥ* R v g) k
      (fun v => R v u) (fun v => R v u⁻¹) (fun v => by rw [← map_mul,mul_inv_cancel,map_one])
      (fun v j l => ⟨compact u hu v j l,compact _ (K.inv_mem hu) v j l⟩) f (hL g i)
  obtain ⟨loss,zero,_,_,bound⟩ := halfSlope g₀ i₀ (cost E) (fun g i => total (L g i))
    (fun g => cost (B g)) W support seed hmove hcmp (by rw [init]; exact gap)
  refine ⟨loss,zero,?_⟩
  simpa only [init,h] using bound

#print axioms uniformChamberSlope
#print axioms moveRows
#print axioms compactFactor
#print axioms halfSlope
end LiuEisenstein.RowBudget

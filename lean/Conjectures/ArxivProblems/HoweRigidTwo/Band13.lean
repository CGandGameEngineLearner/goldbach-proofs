import Conjectures.ArxivProblems.HoweRigidTwo.Band13A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section ScoreFourier. -/
section
open scoped BigOperators Classical
open RigidTwo.SieveFourier RigidTwo.SievePrimitive

namespace RigidTwo.ScoreFourier

set_option maxHeartbeats 600000 in
theorem reduce (F : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (i : Packet) (hf : i.1 ∣ d) :
    SievePrimitive.sum (F.filter fun u => u.Coprime d) w i =
      SievePrimitive.sum (F.filter fun u => u.Coprime (d/i.1)) w i := by
  simp only [SievePrimitive.sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  have hc : u.Coprime d ↔ u.Coprime (d/i.1) ∧ u.Coprime i.1 := by
    rw [← Nat.coprime_mul_iff_right, Nat.div_mul_cancel hf]
  by_cases hu : u.Coprime i.1
  · by_cases hv : u.Coprime (d / i.1)
    · rw [if_pos (hc.mpr ⟨hv, hu⟩), if_pos hv]
    · rw [if_neg (fun h => hv (hc.mp h).1), if_neg hv]
  · have hz := i.2.map_nonunit (fun h => hu ((ZMod.isUnit_iff_coprime u i.1).mp h))
    simp [hc, hu, hz]

set_option maxHeartbeats 600000 in
theorem dist (F : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (P : Finset Packet)
    (hp : ∀ i : Packet, 1 < i.1 → i.1 ∣ d → i.2.IsPrimitive → i ∈ P) :
    ScoreCrt.Dist F w d
      ((∑ i ∈ P, ‖SievePrimitive.sum (F.filter fun u => u.Coprime d) w i‖) / (d.totient : ℝ)) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let F' := F.filter fun u => u.Coprime d
  let π := MonoidHom.id (ZMod d)ˣ
  have hπ : Function.Surjective π := fun x => ⟨x, rfl⟩
  let value := fun i : Packet => ‖SievePrimitive.sum F' w i‖
  let C := (Finset.univ : Finset (Dual (ZMod d)ˣ)).erase 1
  have hsub : C.image (key π) ⊆ P := by
    intro i hi
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₁, h₂, h₃⟩ := valid π hπ χ (Finset.mem_erase.mp hχ).1
    exact hp _ h₁ h₂ h₃
  have hs : (∑ χ ∈ C, value (key π χ)) ≤ ∑ i ∈ P, value i := by
    rw [← Finset.sum_image (injective π hπ).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  intro b hb
  let y : (ZMod d)ˣ := -ZMod.unitOfCoprime b hb
  have hy : (y : ZMod d) = -(b : ZMod d) := by simp [y, ZMod.coe_unitOfCoprime]
  let uval (u : ℕ) : (ZMod d)ˣ := if hu : u.Coprime d then ZMod.unitOfCoprime u hu else 1
  have huval (u : ℕ) (hu : u.Coprime d) : (uval u : ZMod d) = u := by
    rw [show uval u = ZMod.unitOfCoprime u hu from dif_pos hu, ZMod.coe_unitOfCoprime]
  have hres (u : ℕ) : d ∣ u+b ↔ (u : ZMod d) = y := by
    rw [hy, ← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  have hmem (u : ℕ) (hu : u.Coprime d) : uval u ∈ ({y} : Finset (ZMod d)ˣ) ↔ d ∣ u+b := by
    rw [Finset.mem_singleton, hres, ← huval u hu, Units.val_inj]
  have hcount :
      count F' w uval {y} = ∑ u ∈ F with d ∣ u+b, w u := by
    simp only [count, F', Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : d ∣ u+b
    · have hcu := (ZMod.isUnit_iff_coprime u d).mp ((hres u).mp h ▸ y.isUnit)
      simp [hcu, (hmem u hcu).mpr h, h]
    · by_cases hcu : u.Coprime d
      · simp [(hmem u hcu).not.mpr h, h]
      · simp [hcu, h]
  have hraw (χ : Dual (ZMod d)ˣ) :
      raw F' w uval χ = SievePrimitive.sum F' w (key π χ) := by
    apply eq_sum π
    intro u hu _
    exact ⟨uval u, huval u (Finset.mem_filter.mp hu).2, rfl⟩
  have hdisc := discrepancy F' w uval {y} (fun χ => value (key π χ))
    (fun _ _ => norm_nonneg _) (fun χ _ _ => by rw [hraw])
  simp only [Finset.card_singleton, Nat.cast_one, one_mul, ZMod.card_units_eq_totient, hcount] at hdisc
  have htot : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  apply (le_div_iff₀ htot).mpr
  rw [← abs_of_nonneg htot.le, ← abs_mul, sub_mul, ScoreCrt.avg,
    div_mul_cancel₀ _ htot.ne', mul_comm (∑ u ∈ F with d ∣ u+b, w u)]
  exact hdisc.trans hs

end RigidTwo.ScoreFourier
end

/- Upstream section SieveMoment. -/
section
open scoped BigOperators Classical ComplexConjugate
open RigidTwo.MasterDiagonal

namespace RigidTwo.SieveMoment

variable {α ι : Type*} [Fintype ι]

private theorem phase (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨0, by simp, by simp [h]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ h⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem amplify (b : ι → ℕ) (S : Finset α) (f : α → ℕ →* ℂ)
    (t : ι → ℂ) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hlarge : ∀ a ∈ S, H ≤ ‖∑ i, t i * f a (b i)‖) :
    ∃ c : α → ℂ, (∀ a, ‖c a‖ ≤ 1) ∧
      ((S.card : ℝ) * H ^ j) ^ 2 ≤ (∑ i, ‖t i‖ ^ 2) ^ j *
        ∑ u : Fin j → ι, ‖∑ a ∈ S, c a * f a (integerTupleProduct b u)‖ ^ 2 := by
  let z (a : α) := (∑ i, t i * f a (b i)) ^ j
  let w (u : Fin j → ι) := ∏ k, t (u k)
  choose c hc he using fun a => phase (z a)
  refine ⟨c, hc, ?_⟩
  let g (u : Fin j → ι) := ∑ a ∈ S, c a * f a (integerTupleProduct b u)
  have expand (a : α) :
      z a = ∑ u : Fin j → ι, w u * f a (integerTupleProduct b u) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, w, integerTupleProduct, map_prod] using
      Fintype.prod_sum (fun (_ : Fin j) i => t i * f a (b i))
  have eq : (↑(∑ a ∈ S, ‖z a‖) : ℂ) = ∑ u, w u * g u := by
    rw [Complex.ofReal_sum]
    simp_rw [← he, expand, g, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have h : (S.card : ℝ) * H ^ j ≤ ∑ u, ‖w u‖ * ‖g u‖ := by
    calc
      _ ≤ ∑ a ∈ S, ‖z a‖ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro a ha
        unfold z
        rw [norm_pow]
        exact pow_le_pow_left₀ hH (hlarge a ha) _
      _ = ‖∑ u, w u * g u‖ := by
        rw [← eq, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      _ ≤ ∑ u, ‖w u * g u‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul]
  have hweight : (∑ u : Fin j → ι, ‖w u‖ ^ 2) = (∑ i, ‖t i‖ ^ 2) ^ j := by
    calc
      _ = ∑ u : Fin j → ι, ∏ k, ‖t (u k)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro u _
        change ‖∏ k, t (u k)‖ ^ 2 = _
        rw [norm_prod, Finset.prod_pow]
      _ = ∏ _ : Fin j, ∑ i, ‖t i‖ ^ 2 :=
        (Fintype.prod_sum (fun (_ : Fin j) i => ‖t i‖ ^ 2)).symm
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [← hweight]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun u => ‖w u‖) (fun u => ‖g u‖)

theorem count_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset α) (f : α → ℕ →* ℂ) (t : ι → ℂ)
    (j : ℕ) {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hlarge : ∀ a ∈ S, H ≤ ‖∑ i, t i * f a (b i)‖)
    (hf : ∀ a ∈ S, ∀ n : ℕ, ‖f a n‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ d ∈ S, a ≠ d →
      ‖∑ n ∈ Finset.range (x ^ j + 1), f a n * conj (f d n)‖ ≤ D) :
    (S.card : ℝ) * (H ^ j) ^ 2 ≤
      (∑ i, ‖t i‖ ^ 2) ^ j * j.factorial * (↑(x ^ j + 1 : ℕ) + S.card * D) := by
  obtain ⟨c, hc, h⟩ := amplify b S f t j hH hlarge
  have he := ConductorGram.energy_le S (Finset.range (x ^ j + 1)) (fun a n => f a n)
    c hD (fun a _ => hc a) (fun a ha n _ => hf a ha n) hpair
  rw [Finset.card_range] at he
  have hu := ConductorMoment.tuple_sum_le b hinj hp hx j
    (fun n => ‖∑ a ∈ S, c a * f a n‖ ^ 2) (fun _ => sq_nonneg _)
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ((S.card : ℝ) * H ^ j) ^ 2 := by ring
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (Nat.cast_nonneg j.factorial)) (by positivity)
    _ = _ := by ring

end RigidTwo.SieveMoment
end

/- Upstream section SieveMask. -/
section
open scoped BigOperators Classical
open RigidTwo.SieveCrt RigidTwo.SieveFourier RigidTwo.SievePrimitive RigidTwo.SieveProject

namespace RigidTwo.SieveMask

variable {P m j : ℕ} {V : Type} [CommGroup V]

set_option maxHeartbeats 560000 in
def accept (C : Finset (U P)) (a : ℕ) := ∃ x ∈ C, (x : ZMod P) = a

set_option maxHeartbeats 560000 in
noncomputable def masked (C : Finset (U P)) (w : ℕ → ℝ) (a : ℕ) :=
  if accept C a then w a else 0

set_option maxHeartbeats 560000 in
def Cancel (C : Finset (U P)) (except : Packet → Prop) : Prop :=
  ∀ (m : ℕ), P.Coprime m → ∀ i : Packet, except i → ∀ hd : i.1 ∣ P*m,
  ∀ f : U P → U (P*m),
    (∀ x, ZMod.unitsMap (dvd_mul_right P m) (f x) = x⁻¹) →
    (∀ x, ZMod.unitsMap (dvd_mul_left m P) (f x) = 1) →
    (∑ x ∈ C, i.2 (ZMod.unitsMap hd (f x))) = 0

set_option maxHeartbeats 560000 in
theorem unit_iff (C : Finset (U P)) (x : U P) {a : ℕ} (hx : (x : ZMod P) = a) :
    x ∈ C ↔ accept C a := by
  refine ⟨fun h => ⟨x,h,hx⟩,?_⟩
  rintro ⟨y,hy,he⟩
  exact (show y = x from Units.ext (he.trans hx.symm)) ▸ hy

set_option maxHeartbeats 560000 in
theorem killed [NeZero P] [NeZero m] (C : Finset (U P)) (x : V)
    (g : U m →* V) (hc : P.Coprime m) {except : Packet → Prop} (hz : Cancel C except)
    (χ : Dual (U P × V))
    (h : except (key (join (MonoidHom.id (U P)) g) χ)) :
    target (C ×ˢ ({x} : Finset V)) χ = 0 := by
  let π := join (MonoidHom.id (U P)) g
  let i := key π χ
  choose f hf hg using fun y : U P => combine hc y⁻¹ 1
  have hd : i.1 ∣ P*m := (lift π χ).conductor_dvd_level
  have hh := hz m hc i h hd f hf hg
  have he (y : U P) : i.2 (ZMod.unitsMap hd (f y)) =
      χ (Additive.ofMul (y⁻¹, (1:V))) := by
    have hu : π (f y) = (y⁻¹, (1:V)) := Prod.ext (hf y) ((congrArg g (hg y)).trans (map_one g))
    rw [← hu,← unit]
    have hl : DirichletCharacter.changeLevel hd i.2 = lift π χ :=
      (lift π χ).changeLevel_primitiveCharacter
    exact (by rw [← hl]; simp [DirichletCharacter.changeLevel_def])
  simp_rw [he] at hh
  rw [target,Finset.sum_product]
  simp only [Finset.sum_singleton]
  let b := χ (Additive.ofMul ((1:U P),x⁻¹))
  refine Eq.trans ?_ (show (∑ y ∈ C, χ (Additive.ofMul (y⁻¹,(1:V)))) * b = 0 by rw [hh,zero_mul])
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold b
  rw [← AddChar.map_add_eq_mul]
  change χ (Additive.ofMul (y,x)⁻¹) = χ (Additive.ofMul ((y⁻¹,(1:V)) * (1,x⁻¹)))
  simp

end RigidTwo.SieveMask
end

/- Upstream section SieveRealize. -/
section
open scoped BigOperators Classical
open RigidTwo.SieveCrt RigidTwo.SieveFourier RigidTwo.SievePrimitive RigidTwo.SieveProject RigidTwo.SieveMask

namespace RigidTwo.SieveRealize

variable {P m j : ℕ} [NeZero P] [NeZero m] {T : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ} {F : ℕ → Prop}

set_option maxHeartbeats 600000 in
theorem project (hc : P.Coprime m) (hz : Cancel C except)
    (ht : ∀ a ∈ T, w a ≠ 0 → 1 < a ∧ a.Coprime (P*m))
    (hf : Class m j F) {δ : ℝ} (hd : (Nat.totient P : ℝ) * j * δ = C.card)
    (v : ℕ → ℝ)
    (hv : ∀ a ∈ T, v a = if F a then masked C w a else 0) :
    Projects T w (P*m) C.card except δ (∑ a ∈ T, v a) := by
  obtain ⟨V,hV,hvV,g,x,hs,rfl,hx⟩ := hf
  let π := join (MonoidHom.id (U P)) g
  let y (a : ℕ) := if h : a.Coprime (P*m) then ZMod.unitOfCoprime a h else (1 : U (P*m))
  have hy (a : ℕ) (h : a.Coprime (P*m)) : (y a : ZMod (P*m)) = a := by
    unfold y
    rw [dif_pos h,ZMod.coe_unitOfCoprime]
  refine ⟨U P × V,inferInstance,inferInstance,π,fun a => π (y a),C ×ˢ {x},
    onto hc Function.surjective_id hs,?_,killed C x g hc hz,?_,?_,?_⟩
  · exact fun a ha ho => ⟨y a,hy a (ht a ha ho).2,rfl⟩
  · simp
  · simpa only [Finset.card_product, Finset.card_singleton,mul_one,Fintype.card_prod,
      Nat.cast_mul, U,ZMod.card_units_eq_totient] using hd
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hv a ha,masked]
  by_cases hw : w a = 0
  · simp [hw]
  obtain ⟨hl,hu⟩ := ht a ha hw
  have he : π (y a) ∈ C ×ˢ ({x} : Finset V) ↔ accept C a ∧ F a := by
    rw [Finset.mem_product, Finset.mem_singleton]
    exact and_congr (unit_iff C _ (reduce (dvd_mul_right P m) _ (hy a hu)))
      (hx a hl _ (reduce (dvd_mul_left m P) _ (hy a hu)))
  simp only [he]
  by_cases h : F a <;> simp [h]

end RigidTwo.SieveRealize
end

/- Upstream section SieveKernel. -/
section
open scoped Classical

namespace RigidTwo.SieveKernel

variable {Q r : ℕ}

theorem square_dvd (hd : r ∣ Q) : r ^ 2 ∣ Q * r := by
  simpa only [pow_two] using (mul_dvd_mul hd (dvd_refl r) : r * r ∣ Q * r)

abbrev reduce (Q r : ℕ) : (ZMod (Q * r))ˣ →* (ZMod Q)ˣ :=
  ZMod.unitsMap (dvd_mul_right Q r)

abbrev reduceSquare (hd : r ∣ Q) : (ZMod (Q * r))ˣ →* (ZMod (r ^ 2))ˣ :=
  ZMod.unitsMap (square_dvd hd)

def joint (hd : r ∣ Q) (H : Subgroup (ZMod Q)ˣ) : Subgroup (ZMod (Q * r))ˣ :=
  H.comap (reduce Q r) ⊓ (reduceSquare hd).ker

private theorem lcm_eq (hd : r ∣ Q) (hs : Squarefree Q) :
    Nat.lcm Q (r ^ 2) = Q * r := by
  obtain ⟨q, hq⟩ := hd
  have hc : r.Coprime q := Nat.coprime_of_squarefree_mul (hq ▸ hs)
  rw [hq, pow_two, Nat.lcm_mul_left, hc.symm.lcm_eq_mul, Nat.mul_assoc]

theorem eq_of_reductions [NeZero Q] (hr : r.Prime) (hd : r ∣ Q) (hs : Squarefree Q)
    {x y : (ZMod (Q * r))ˣ} (hQ : reduce Q r x = reduce Q r y)
    (hr2 : reduceSquare hd x = reduceSquare hd y) : x = y := by
  letI : NeZero (Q * r) := ⟨mul_ne_zero (NeZero.ne Q) hr.ne_zero⟩
  let a := (x : ZMod (Q * r)).val
  let b := (y : ZMod (Q * r)).val
  have ha : (x : ZMod (Q * r)) = a := (ZMod.natCast_zmod_val _).symm
  have hb : (y : ZMod (Q * r)) = b := (ZMod.natCast_zmod_val _).symm
  have hModQ : a ≡ b [MOD Q] := by
    apply (ZMod.natCast_eq_natCast_iff a b Q).mp
    have h := congrArg (fun u : (ZMod Q)ˣ => (u : ZMod Q)) hQ
    simpa only [reduce, ZMod.unitsMap_val, ha, hb, ZMod.cast_natCast (dvd_mul_right Q r)] using h
  have hModSquare : a ≡ b [MOD r ^ 2] := by
    apply (ZMod.natCast_eq_natCast_iff a b (r ^ 2)).mp
    have h := congrArg (fun u : (ZMod (r ^ 2))ˣ => (u : ZMod (r ^ 2))) hr2
    simpa only [reduceSquare, ZMod.unitsMap_val, ha, hb, ZMod.cast_natCast (square_dvd hd)] using h
  apply Units.ext
  rw [ha, hb, ZMod.natCast_eq_natCast_iff, ← lcm_eq hd hs]
  exact Nat.mod_lcm hModQ hModSquare

theorem index_le [NeZero Q] (hr : r.Prime) (hd : r ∣ Q) (hs : Squarefree Q)
    (H : Subgroup (ZMod Q)ˣ) : r * H.index ≤ (joint hd H).index := by
  letI : NeZero (Q * r) := ⟨mul_ne_zero (NeZero.ne Q) hr.ne_zero⟩
  let J := joint hd H
  let f (x : J) : H := ⟨reduce Q r x.val, x.property.1⟩
  have hf : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    have h1 : reduce Q r x.val = reduce Q r y.val := congrArg (fun u : H => u.val) heq
    have hx : reduceSquare hd x.val = 1 := x.property.2
    have hy : reduceSquare hd y.val = 1 := y.property.2
    exact eq_of_reductions hr hd hs h1 (hx.trans hy.symm)
  have hc : Nat.card J ≤ Nat.card H := Nat.card_le_card_of_injective f hf
  have hUnit : Nat.card (ZMod (Q * r))ˣ = r * Nat.card (ZMod Q)ˣ := by
    simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    letI : Fact r.Prime := ⟨hr⟩
    rw [Nat.mul_comm Q r, Nat.totient_mul_of_dvd hd]
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := ↥H))
  calc
    Nat.card H * (r * H.index) = r * Nat.card (ZMod Q)ˣ := by rw [← H.card_mul_index]; ac_rfl
    _ = Nat.card (ZMod (Q * r))ˣ := hUnit.symm
    _ = Nat.card J * J.index := J.card_mul_index.symm
    _ ≤ _ := Nat.mul_le_mul_right J.index hc

theorem quotient_eq_iff (hd : r ∣ Q) (H : Subgroup (ZMod Q)ˣ) (x y : (ZMod (Q * r))ˣ) :
    QuotientGroup.mk' (joint hd H) x = QuotientGroup.mk' (joint hd H) y ↔
      QuotientGroup.mk' H (reduce Q r x) = QuotientGroup.mk' H (reduce Q r y) ∧
        reduceSquare hd x = reduceSquare hd y := by
  simp only [QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]
  change (reduce Q r (x / y) ∈ H ∧ reduceSquare hd (x / y) = 1) ↔ _
  rw [map_div, map_div, div_eq_one]

end RigidTwo.SieveKernel
end

/- Upstream section SieveTarget. -/
section
open scoped BigOperators Classical
open RigidTwo.SieveCrt RigidTwo.SieveCoset RigidTwo.SieveKernel

namespace RigidTwo.SieveTarget

variable {Q r a A : ℕ}

set_option maxHeartbeats 560000 in
noncomputable def center (x : U Q) (A : ℕ) := (-1 : U Q) / x^A

set_option maxHeartbeats 560000 in
theorem meets_iff (H : Subgroup (U Q)) (x u : U Q) (hu : (u : ZMod Q) = a) :
    QuotientGroup.mk' H u = QuotientGroup.mk' H (center x A) ↔ meets a H x A := by
  have hc : center x A / u = (-1 : U Q) / (u * x^A) := by
    simp only [center,div_eq_mul_inv,mul_inv_rev,mul_assoc]
  rw [eq_comm,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,
    QuotientGroup.eq_iff_div_mem,hc,meets]
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    rw [← hu, ← Units.val_mul, ← mul_assoc, mul_div_cancel, Units.val_neg, Units.val_one, neg_add_cancel]
  · rintro ⟨y,hy,he⟩
    have hh : u * (x ^ A * y) = -1 := by
      apply Units.ext
      rw [Units.val_mul,hu]
      exact eq_neg_of_add_eq_zero_left he
    rw [← hh,← mul_assoc,mul_comm (u * x^A) y,mul_div_cancel_right]
    exact hy

set_option maxHeartbeats 560000 in
theorem card {m : ℕ} [NeZero m] (H : Subgroup (U m)) :
    Fintype.card (U m ⧸ H) = H.index := by
  rw [← Nat.card_eq_fintype_card,Subgroup.index_eq_card]

set_option maxHeartbeats 560000 in
theorem high [NeZero Q] (H : Subgroup (U Q)) (x : U Q) (A : ℕ) :
    Class Q H.index (fun a => meets a H x A) := by
  refine ⟨U Q ⧸ H,inferInstance,inferInstance,QuotientGroup.mk' H,
    QuotientGroup.mk' H (center x A),QuotientGroup.mk'_surjective H,card H,?_⟩
  exact fun _ _ u hu => meets_iff H x u hu

set_option maxHeartbeats 560000 in
theorem lifted [NeZero Q] (hr : r.Prime) (hd : r ∣ Q)
    (H : Subgroup (U Q)) (x : U Q) (A : ℕ)
    (hr2 : 2 < r) (hodd : oddOrder H) :
    (∀ a : ℕ, 1 < a → a.Coprime (Q*r) → ¬(meets a H x A ∧ r^2 ∣ a^2-1)) ∨
    Class (Q*r) (joint hd H).index (fun a => meets a H x A ∧ r^2 ∣ a^2-1) := by
  letI : NeZero (Q*r) := ⟨mul_ne_zero (NeZero.ne Q) hr.ne_zero⟩
  by_cases hh : ∃ a : ℕ, 1 < a ∧ a.Coprime (Q*r) ∧ meets a H x A ∧ r^2 ∣ a^2-1
  · right
    obtain ⟨a,ha2,ha,hm,hl⟩ := hh
    let u := ZMod.unitOfCoprime a ha
    have hu : (u : ZMod (Q*r)) = a := ZMod.coe_unitOfCoprime _ _
    have h1 := (meets_iff (A := A) H x (SieveKernel.reduce Q r u)
      (SieveCrt.reduce (dvd_mul_right Q r) u hu)).mpr hm
    let J := joint hd H
    refine ⟨U (Q*r) ⧸ J,inferInstance,inferInstance,QuotientGroup.mk' J,
      QuotientGroup.mk' J u,QuotientGroup.mk'_surjective J,card J,?_⟩
    intro b hb2 v hv
    rw [quotient_eq_iff hd H,h1,
      meets_iff H x _ (SieveCrt.reduce (dvd_mul_right Q r) v hv)]
    refine and_congr_right fun hv' => ?_
    have hre : reduceSquare hd v = reduceSquare hd u ↔ b ≡ a [MOD r^2] := by
      rw [← Units.val_inj]
      change (↑(ZMod.unitsMap (square_dvd hd) v) : ZMod (r^2)) =
        (↑(ZMod.unitsMap (square_dvd hd) u) : ZMod (r^2)) ↔ _
      rw [SieveCrt.reduce _ v hv,SieveCrt.reduce _ u hu,ZMod.natCast_eq_natCast_iff]
    rw [hre]
    constructor
    · intro he
      have ha' := ((Nat.modEq_iff_dvd' (Nat.one_le_pow 2 a ha2.le)).mpr hl).symm
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 b hb2.le)).mp ((he.pow 2).trans ha').symm
    · exact fun hb' => unique_lift hr hr2 hd hodd hv' hm hb2 ha2 hb' hl
  · exact Or.inl fun a h1 ha h => hh ⟨a,h1,ha,h⟩

end RigidTwo.SieveTarget
end

/- Upstream section SieveSigns. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt

namespace RigidTwo.SieveSigns

set_option maxHeartbeats 600000 in
def signs (m : ℕ) : Subgroup (ZMod m)ˣ where
  carrier := {x | x ^ 2 = 1}
  one_mem' := one_pow _
  mul_mem' {x y} hx hy := by
    change x ^ 2 = 1 at hx
    change y ^ 2 = 1 at hy
    change (x * y) ^ 2 = 1
    rw [mul_pow, hx, hy, mul_one]
  inv_mem' {x} hx := by
    change x ^ 2 = 1 at hx
    change x⁻¹ ^ 2 = 1
    rw [inv_pow, hx, inv_one]

set_option maxHeartbeats 600000 in
@[simp] theorem mem_signs {m : ℕ} (x : (ZMod m)ˣ) :
    x ∈ signs m ↔ x ^ 2 = 1 := Iff.rfl

set_option maxHeartbeats 600000 in
private theorem split_iff {W : Finset ℕ} (hW : Primes W) (x : (ZMod (modulus W))ˣ) :
    x ∈ signs (modulus W) ↔ ∀ p : ↥W, split hW x p ∈ signs p.val := by
  simp only [mem_signs]
  constructor
  · intro hx p
    have h := congrFun (congrArg (split hW) hx) p
    rw [map_pow, map_one] at h
    exact h
  · intro h
    apply (split hW).injective
    rw [map_pow, map_one]
    exact funext h

set_option maxHeartbeats 600000 in
private theorem card_signs_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    Nat.card (signs p) = 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact (2 < p) := ⟨h2⟩
  let T : Finset (ZMod p)ˣ := {1, -1}
  have e : ↥(signs p) ≃ ↥T := Equiv.subtypeEquivRight fun x => by
    rw [mem_signs]
    change x ^ 2 = 1 ↔ x ∈ ({1, -1} : Finset (ZMod p)ˣ)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      exact Units.eq_or_eq_neg_of_sq_eq_sq x 1 (by simpa only [one_pow] using hx)
    · rintro (rfl | rfl) <;> simp
  have hn : (1 : (ZMod p)ˣ) ≠ -1 := by
    intro he
    exact ZMod.neg_one_ne_one (congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) he.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [T, hn]

set_option maxHeartbeats 600000 in
theorem index_mul_g {W : Finset ℕ} (hW : Primes W) (h2 : ∀ p ∈ W, 2 < p) :
    ((signs (modulus W)).index : ℝ) * SieveLoss.g W = 1 := by
  let e : ↥(signs (modulus W)) ≃ (∀ p : ↥W, ↥(signs p.val)) :=
    ((split hW).toEquiv.subtypeEquiv (split_iff hW)).trans Equiv.subtypePiEquivPi
  have hSigns : Nat.card (signs (modulus W)) = ∏ p ∈ W, (2 : ℕ) := by
    rw [Nat.card_congr e, Nat.card_pi]
    calc
      _ = ∏ _ : ↥W, (2 : ℕ) := Finset.prod_congr rfl fun p _ =>
        card_signs_prime (hW p.val p.property) (h2 p.val p.property)
      _ = _ := Finset.prod_coe_sort W (fun _ => 2)
  have hUnits : Nat.card (ZMod (modulus W))ˣ = ∏ p ∈ W, (p - 1) := by
    rw [Nat.card_congr (split hW).toEquiv, Nat.card_pi]
    calc
      _ = ∏ p : ↥W, (p.val - 1) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        letI : NeZero p.val := ⟨(hW p.val p.property).ne_zero⟩
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (hW p.val p.property)]
      _ = _ := Finset.prod_coe_sort W (fun p => p - 1)
  have he := (signs (modulus W)).card_mul_index
  rw [hSigns, hUnits] at he
  have hreal : (∏ p ∈ W, (2 : ℝ)) * ((signs (modulus W)).index : ℝ) =
      ∏ p ∈ W, ((p : ℝ) - 1) := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) he
    push_cast at hh
    rw [hh]
    exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (hW p hp).one_le, Nat.cast_one]
  have hpos : 0 < ∏ p ∈ W, ((p : ℝ) - 1) := by
    exact Finset.prod_pos fun p hp => sub_pos.mpr (by exact_mod_cast (hW p hp).one_lt)
  change ((signs (modulus W)).index : ℝ) * (∏ p ∈ W, 2 / ((p : ℝ) - 1)) = 1
  rw [Finset.prod_div_distrib, ← mul_div_assoc,
    mul_comm ((signs (modulus W)).index : ℝ), hreal, div_self hpos.ne']

set_option maxHeartbeats 600000 in
theorem quotient_eq_one_iff {W : Finset ℕ} (hW : Primes W) {a : ℕ} (ha : 1 < a)
    (x : (ZMod (modulus W))ˣ) (hx : (x : ZMod (modulus W)) = a) :
    QuotientGroup.mk' (signs (modulus W)) x = 1 ↔ W ⊆ SieveSubtract.hits a := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, split_iff hW]
  have ha2 : 1 < a ^ 2 := one_lt_pow₀ ha (by decide)
  have hOne (p : ↥W) : split hW x p ∈ signs p.val ↔ p.val ∈ SieveSubtract.hits a := by
    rw [mem_signs, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, split_nat hW x a hx]
    rw [SieveSubtract.hits, Nat.mem_primeFactors]
    have hd : p.val ∣ a ^ 2 - 1 ↔ (a : ZMod p.val) ^ 2 = 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha2.le, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
    exact ⟨fun h => ⟨hW p.val p.property, hd.mpr h, (Nat.sub_pos_of_lt ha2).ne'⟩,
      fun h => hd.mp h.2.1⟩
  exact ⟨fun h p hp => (hOne ⟨p,hp⟩).mp (h ⟨p,hp⟩),
    fun h p => (hOne p).mpr (h p.property)⟩

end RigidTwo.SieveSigns
end

/- Upstream section SieveActual. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.SieveCrt RigidTwo.SievePrimitive RigidTwo.SieveProject RigidTwo.SieveMask
open RigidTwo.SieveSigns RigidTwo.SieveLoss RigidTwo.SieveSubtract RigidTwo.ShortCount RigidTwo.SieveScreen

namespace RigidTwo.SieveActual

variable {P d b A : ℕ} [NeZero P] [NeZero d] {T Q W : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ}

set_option maxHeartbeats 670000 in
noncomputable def scale (C : Finset (U P)) (d j : ℕ) : ℝ :=
  C.card / ((Nat.totient P : ℝ) * (Nat.totient (d^2) * (j:ℝ)))

set_option maxHeartbeats 670000 in
theorem scale_eq (C : Finset (U P)) (d j : ℕ) [NeZero d] (hj : 0 < j) :
    (Nat.totient P : ℝ) * (Nat.totient (d^2) * (j:ℝ)) * scale C d j = C.card := by
  have hp := Nat.totient_pos.mpr (NeZero.pos P)
  have hd := Nat.totient_pos.mpr (pow_pos (NeZero.pos d) 2)
  exact mul_div_cancel₀ _ (by positivity)

set_option maxHeartbeats 670000 in
theorem main (hQ : Primes Q) (hW : Primes W) (h2 : ∀ p ∈ W, 2 < p)
    (hp : P.Coprime (d^2 * modulus Q * modulus W))
    (hd : (d^2).Coprime (modulus Q)) (hc : (d^2 * modulus Q).Coprime (modulus W))
    (hz : Cancel C except)
    (ht : ∀ a ∈ T, w a ≠ 0 → 1 < a ∧ a.Coprime (P*(d^2*modulus Q*modulus W)))
    (hb : b.Coprime d) (H : Subgroup (U (modulus Q))) (x : U (modulus Q)) (A : ℕ) :
    Projects T w (P*d^2*modulus Q*modulus W) C.card except
      (scale C d H.index * g W) (price T (weight (masked C w) b d A H x) hits W) := by
  letI : NeZero (modulus Q) := ⟨(MasterLaw.squarefree hQ).ne_zero⟩
  letI : NeZero (modulus W) := ⟨(MasterLaw.squarefree hW).ne_zero⟩
  have hh : Class (modulus W) (signs (modulus W)).index (fun a => W ⊆ hits a) := by
    let J := signs (modulus W)
    refine ⟨U (modulus W) ⧸ J,inferInstance,inferInstance,QuotientGroup.mk' J,
      1,QuotientGroup.mk'_surjective J,SieveTarget.card J,?_⟩
    exact fun _ ha u hu => quotient_eq_one_iff hW ha u hu
  have hj : 0 < H.index := by
    rw [← SieveTarget.card H]
    exact Fintype.card_pos
  have hf := product hc (product hd (paid b (hb.pow_right 2)) (SieveTarget.high H x A)) hh
  rw [mul_assoc P (d^2),mul_assoc P]
  refine SieveRealize.project hp hz ht hf ?_
    (fun a => if W ⊆ hits a then weight (masked C w) b d A H x a else 0) ?_
  · push_cast
    rw [← scale_eq C d H.index hj,← mul_one ((Nat.totient P:ℝ) * _ * scale C d H.index),
      ← index_mul_g hW h2]
    ring
  · intro a _
    unfold weight
    by_cases h : W ⊆ hits a <;> simp [h]

end RigidTwo.SieveActual
end

/- Upstream section SieveForbidden. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.SieveCrt RigidTwo.SievePrimitive RigidTwo.SieveProject RigidTwo.SieveMask
open RigidTwo.SieveLoss RigidTwo.SieveScreen RigidTwo.SieveActual RigidTwo.SieveKernel RigidTwo.SieveTarget

namespace RigidTwo.SieveForbidden

variable {P d b A r : ℕ} [NeZero P] [NeZero d] {T Q : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ}

set_option maxHeartbeats 670000 in
theorem bound (C : Finset (U P)) {j k : ℕ} (hj : r*j ≤ k)
    (hr : 0 < r) (hj' : 0 < j) : scale C d k ≤ scale C d j * (1/(r:ℝ)) := by
  have hp := Nat.totient_pos.mpr (NeZero.pos P)
  have hd := Nat.totient_pos.mpr (pow_pos (NeZero.pos d) 2)
  unfold scale
  rw [div_mul_div_comm,mul_one,mul_assoc (Nat.totient P : ℝ),
    mul_assoc (Nat.totient (d^2):ℝ),mul_comm (j:ℝ) (r:ℝ)]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)) (by positivity)

set_option maxHeartbeats 670000 in
theorem project (hQ : Primes Q) (hr : r ∈ Q)
    (hp : P.Coprime (d^2 * (modulus Q*r)))
    (hd : (d^2).Coprime (modulus Q*r)) (hz : Cancel C except)
    (ht : ∀ a ∈ T, w a ≠ 0 → 1 < a ∧ a.Coprime (P*(d^2*(modulus Q*r))))
    (hb : b.Coprime d) (H : Subgroup (U (modulus Q))) (x : U (modulus Q)) (A : ℕ)
    (hr2 : 2 < r) (hodd : SieveCoset.oddOrder H) :
    liftPrice T (weight (masked C w) b d A H x) r = 0 ∨
    ∃ α, α ≤ scale C d H.index * (1/(r:ℝ)) ∧
      Projects T w (P*d^2*modulus Q*r) C.card except α
        (liftPrice T (weight (masked C w) b d A H x) r) := by
  have hs := MasterLaw.squarefree hQ
  letI : NeZero (modulus Q) := ⟨hs.ne_zero⟩
  letI : NeZero r := ⟨(hQ r hr).ne_zero⟩
  have hdiv : r ∣ modulus Q := Finset.dvd_prod_of_mem _ hr
  rcases lifted (hQ r hr) hdiv H x A hr2 hodd with hu | hu
  · left
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases hw : w a = 0
    · simp [weight,masked,hw]
    obtain ⟨hl,ha'⟩ := ht a ha hw
    have hc : a.Coprime (modulus Q*r) :=
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp ha').2).2
    by_cases h : r^2 ∣ a^2-1
    · have hn := fun hm => hu a hl hc ⟨hm,h⟩
      rw [if_pos h,weight,if_neg (fun he => hn he.2)]
    · simp [h]
  · right
    have hi := index_le (hQ r hr) hdiv hs H
    have hj : 0 < H.index := by rw [← SieveTarget.card H]; exact Fintype.card_pos
    have hk := (mul_pos (hQ r hr).pos hj).trans_le hi
    refine ⟨_,bound C hi (hQ r hr).pos hj,?_⟩
    rw [mul_assoc (P*d^2),mul_assoc P]
    refine SieveRealize.project hp hz ht (product hd (paid b (hb.pow_right 2)) hu)
      ?_ (fun a => if r^2 ∣ a^2-1 then weight (masked C w) b d A H x a else 0) ?_
    · rw [Nat.cast_mul]
      exact scale_eq C d _ hk
    · intro a _
      by_cases h : r^2 ∣ a^2-1 <;> simp [h,weight]

end RigidTwo.SieveForbidden
end

/- Upstream section SieveShape. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.SieveCrt RigidTwo.SievePrimitive RigidTwo.SieveMask
open RigidTwo.SieveTransition RigidTwo.SieveScreen RigidTwo.SieveActual

namespace RigidTwo.SieveShape

variable {P d b A z : ℕ} [NeZero P] [NeZero d] {T Q : Finset ℕ}
    {C : Finset (U P)} {except : Packet → Prop} {w : ℕ → ℝ}

set_option maxHeartbeats 650000 in
structure Data (T Q : Finset ℕ) (P d z : ℕ) (w : ℕ → ℝ) : Prop where
  primes : Primes Q
  hp : P = 1 ∨ P.Prime
  pd : P.Coprime d
  pq : P.Coprime (modulus Q)
  dq : d.Coprime (modulus Q)
  small : SievePaid.small ∣ d
  supp : ∀ a ∈ T, w a ≠ 0 → a.Prime ∧ z < a ∧ a.Coprime P ∧ a.Coprime d ∧ a.Coprime (modulus Q)

omit [NeZero P] [NeZero d] in
set_option maxHeartbeats 650000 in
theorem off (h : Data T Q P d z w) {p : ℕ} (hm : p ∈ primes d P z Q) :
    p.Coprime P ∧ p.Coprime d ∧ p.Coprime (modulus Q) ∧ 2 < p := by
  obtain ⟨_,hp,hd,hq,hp'⟩ := Finset.mem_filter.mp hm
  refine ⟨?_,hp.coprime_iff_not_dvd.mpr hd,hp.coprime_iff_not_dvd.mpr hq,?_⟩
  · rcases h.hp with he | hpr
    · rw [he]; exact Nat.coprime_one_right _
    · exact (Nat.coprime_primes hp hpr).mpr hp'
  · refine lt_of_le_of_ne hp.two_le ?_
    intro he
    exact hd (he ▸ ((by decide : 2 ∣ SievePaid.small).trans h.small))

set_option maxHeartbeats 650000 in
theorem shape (h : Data T Q P d z w) (hc : Cancel C except)
    (hb : b.Coprime d) (H : Subgroup (U (modulus Q))) (x : U (modulus Q)) (A : ℕ)
    (hodd : SieveCoset.oddOrder H) :
    Shape T Q (P*d^2) d P z C.card w (weight (masked C w) b d A H x)
      except (scale C d H.index) := by
  refine ⟨by unfold scale; positivity,?_,?_⟩
  · intro W hw
    have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp hw).1
    have hW : Primes W := fun i hi => (Finset.mem_filter.mp (hs hi)).2.1
    have hu : P.Coprime (modulus W) :=
      Nat.coprime_prod_right_iff.mpr fun i hi => (off h (hs hi)).1.symm
    have hv : (d^2 * modulus Q).Coprime (modulus W) := by
      refine Nat.coprime_prod_right_iff.mpr fun i hi => ?_
      obtain ⟨_,hd,hq,_⟩ := off h (hs hi)
      exact ((hd.pow_right 2).mul_right hq).symm
    refine main h.primes hW (fun i hi => (off h (hs hi)).2.2.2)
      (((h.pd.pow_right 2).mul_right h.pq).mul_right hu) (h.dq.pow_left 2) hv hc ?_ hb H x A
    intro a ha hw'
    obtain ⟨hp,hl,hP,hd,hq⟩ := h.supp a ha hw'
    have hcr : a.Coprime (modulus W) := by
      refine Nat.coprime_prod_right_iff.mpr fun i hi => ?_
      have he := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hs hi)).1)
      exact (Nat.coprime_primes hp (hW i hi)).mpr (lt_of_le_of_lt he hl).ne'
    exact ⟨hp.one_lt,hP.mul_right (((hd.pow_right 2).mul_right hq).mul_right hcr)⟩
  · intro r hr
    have hrq : r ∣ modulus Q := Finset.dvd_prod_of_mem _ hr
    have hr2 : 2 < r := by
      by_contra! hn
      have he := le_antisymm hn (h.primes _ hr).two_le
      have hbad := Nat.dvd_gcd ((by decide : 2 ∣ SievePaid.small).trans h.small)
        (he ▸ hrq : 2 ∣ modulus Q)
      rw [h.dq.gcd_eq_one] at hbad
      exact Nat.prime_two.not_dvd_one hbad
    refine SieveForbidden.project h.primes hr ((h.pd.pow_right 2).mul_right
      (h.pq.mul_right (h.pq.of_dvd_right hrq)))
      ((h.dq.mul_right (h.dq.of_dvd_right hrq)).pow_left 2) hc ?_ hb H x A hr2 hodd
    intro a ha hw
    obtain ⟨hp,_,hP,hd,hq⟩ := h.supp a ha hw
    exact ⟨hp.one_lt,hP.mul_right ((hd.pow_right 2).mul_right
      (hq.mul_right (hq.of_dvd_right hrq)))⟩

end RigidTwo.SieveShape
end

/- Upstream section SieveFrame. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.SieveLower RigidTwo.SieveScreen RigidTwo.SieveLoss
open RigidTwo.SieveTransition RigidTwo.SieveShape

namespace RigidTwo.SieveFrame

variable {T Q S : Finset ℕ} {P d z N X K : ℕ} {w : ℕ → ℝ}

set_option maxHeartbeats 600000 in
theorem count (U : Finset ℕ) (hu : Primes U) (z : ℕ) :
    (indices U z).card ≤ z^441 := by
  let A := indices U z
  have he (W) (hw : W ∈ A) : (modulus W).primeFactors = W :=
    Nat.primeFactors_prod fun _ h => hu _ (Finset.mem_powerset.mp (Finset.mem_filter.mp hw).1 h)
  have hi : Set.InjOn modulus ↑A := by
    intro W hw V hv h
    exact (he W hw).symm.trans ((congrArg Nat.primeFactors h).trans (he V hv))
  have hs : A.image modulus ⊆ Finset.Icc 1 (z^441) := by
    intro m hm
    obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_Icc.mpr
      ⟨Finset.prod_pos fun p hp => (hu p (Finset.mem_powerset.mp ha hp)).pos,hb⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi,Nat.card_Icc] at hh
  simpa using hh

set_option maxHeartbeats 600000 in
theorem inv_le {x : ℕ} (hx : 0 < x) (h : ∀ p ∈ Q, x ≤ p) (hK : Q.card ≤ K) :
    invSum Q ≤ (K:ℝ) / x := by
  calc
    _ ≤ ∑ _p ∈ Q, 1/(x:ℝ) := Finset.sum_le_sum fun p hp =>
      one_div_le_one_div_of_le (by exact_mod_cast hx) (Nat.cast_le.mpr (h p hp))
    _ = (Q.card:ℝ) / x := by rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (Nat.cast_nonneg _)

set_option maxHeartbeats 600000 in
theorem frame [NeZero P] [NeZero d] (h : Data T Q P d z w) (hX : 1 ≤ X)
    (hx : ∀ p ∈ Q, p ≤ X) (hK : Q.card ≤ K)
    (hn : (P*d^2) * X^K * max (z^441) X ≤ N) : Frame Q (P*d^2) d P z N := by
  have hu : modulus Q ≤ X^K := by
    refine le_trans (Finset.prod_le_prod' hx) ?_
    rw [Finset.prod_const]
    exact Nat.pow_le_pow_right hX hK
  have hb (m : ℕ) (hm : m ≤ max (z^441) X) : P*d^2 * modulus Q * m ≤ N :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hm).trans hn
  refine ⟨mul_pos (NeZero.pos P) (pow_pos (NeZero.pos d) _),h.primes,?_,?_,hb _ (le_max_left _ _),
    fun r hr => hb _ ((hx r hr).trans (le_max_right _ _))⟩
  · intro p hp
    have hh : p ∣ modulus Q := Finset.dvd_prod_of_mem _ hp
    exact (h.primes p hp).coprime_iff_not_dvd.mp
      ((h.pq.of_dvd_right hh).symm.mul_right ((h.dq.of_dvd_right hh).symm.pow_right 2))
  · intro p hp
    obtain ⟨ha,hb,_,_⟩ := off h hp
    exact (Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd.mp (ha.mul_right (hb.pow_right 2))

end RigidTwo.SieveFrame
end

/- Upstream section SieveGeometry. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.SieveLower RigidTwo.SieveScreen RigidTwo.SieveLoss
open RigidTwo.SieveTransition RigidTwo.SieveShape RigidTwo.SieveMain RigidTwo.SieveFrame
open RigidTwo.SieveMask RigidTwo.SieveCrt RigidTwo.SievePrimitive RigidTwo.SieveActual

namespace RigidTwo.SieveGeometry

variable {T Q : Finset ℕ} {P d z N X K x E L Y n : ℕ} {w : ℕ → ℝ}
    {C : Finset (U P)} {except : Packet → Prop} {e t M : ℝ}

set_option maxHeartbeats 650000 in
structure Terms (P d z K x E L n Y : ℕ) (Q : Finset ℕ) (C : Finset (U P))
    (μ e t M : ℝ) : Prop where
  size : M * ((n:ℝ) + 2 * ((Y:ℝ)+1) / z) ≤
    scale C d (L^2 * Nat.card {y : U (modulus Q) // y^E = 1}) * μ / (4 * factor z)
  err : t + μ * ((K:ℝ) / x) ≤ μ / (8 * factor z)
  cap : ((↑(z^441 : ℕ) : ℝ) + K) * (C.card * e) ≤
    scale C d (L^2 * Nat.card {y : U (modulus Q) // y^E = 1}) * μ / (8 * factor z)

set_option maxHeartbeats 650000 in
theorem mono [NeZero P] [NeZero d] {i j : ℕ} (C : Finset (U P)) (h : i ≤ j) (hi : 0 < i) :
    scale C d j ≤ scale C d i := by
  have hp := Nat.totient_pos.mpr (NeZero.pos P)
  have hd := Nat.totient_pos.mpr (pow_pos (NeZero.pos d) 2)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

set_option maxHeartbeats 650000 in
theorem geometry [NeZero P] [NeZero d] (A : ℕ)
    (h : Data T Q P d z w) (hc : Cancel C except)
    (hx : 0 < x) (hX : 1 ≤ X) (hlo : ∀ p ∈ Q, x ≤ p) (hhi : ∀ p ∈ Q, p ≤ X)
    (hK : Q.card ≤ K) (hn : (P*d^2) * X^K * max (z^441) X ≤ N)
    (hz : 1 < z) (hw : ∀ a ∈ T, 0 ≤ w a) (he : 0 ≤ e)
    (ht : Terms P d z K x E L n Y Q C (∑ a ∈ T, w a) e t M) :
    SieveSupply.Geometry T Q (P*d^2) d P z N C.card E A L n Y w (masked C w) except t e M := by
  refine ⟨frame h hX hhi hK hn,?_⟩
  intro b hb _ _ H hpow hi u
  have hh := shape h hc hb H u A hpow.2
  have hμ := Finset.sum_nonneg hw
  letI : NeZero (modulus Q) := ⟨(MasterLaw.squarefree h.primes).ne_zero⟩
  have hj : 0 < H.index := by rw [← SieveTarget.card H]; exact Fintype.card_pos
  have hf := factor_pos hz
  have hm := mul_le_mul_of_nonneg_right (mono (d := d) C hi hj) hμ
  refine ⟨_,hh,ht.size.trans (div_le_div_of_nonneg_right hm (by positivity)),?_⟩
  have h1 := mul_le_mul_of_nonneg_left ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (inv_le hx hlo hK) hμ)).trans ht.err) hh.pos
  have hcard := SieveFrame.count (primes d P z Q)
    (fun p hp => (Finset.mem_filter.mp hp).2.1) z
  have h2 := (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr hcard) (Nat.cast_le.mpr hK))
    (mul_nonneg (Nat.cast_nonneg C.card) he)).trans
      (ht.cap.trans (div_le_div_of_nonneg_right hm (by positivity)))
  exact (add_le_add h1 h2).trans_eq (by ring)

end RigidTwo.SieveGeometry
end

/- Upstream section SieveBalance. -/
section
open scoped BigOperators Classical

namespace RigidTwo.SieveBalance

private theorem exists_ne_one {U : Type*} [Monoid U] (ψ : U →* ℂ) (hψ : ψ ≠ 1) :
    ∃ x, ψ x ≠ 1 := by
  by_contra! h
  exact hψ (DFunLike.ext _ _ fun x => h x)

private theorem sum_nontrivial {U : Type*} [Group U] [Fintype U]
    (ψ : U →* ℂ) (hψ : ψ ≠ 1) : (∑ x : U, ψ x) = 0 := by
  obtain ⟨t, ht⟩ := exists_ne_one ψ hψ
  have he : (∑ x : U, ψ (t * x)) = ∑ x : U, ψ x :=
    Equiv.sum_comp (Equiv.mulLeft t) ψ
  simp only [map_mul, ← Finset.mul_sum] at he
  have hz : (ψ t - 1) * (∑ x : U, ψ x) = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)

private theorem sum_compl_nontrivial {U : Type*} [Group U] [Fintype U] [DecidableEq U]
    (Z : Finset U) (ψ : U →* ℂ) (hψ : ψ ≠ 1) :
    (∑ v ∈ Zᶜ, ψ v) = -(∑ v ∈ Z, ψ v) := by
  have h := Finset.sum_add_sum_compl Z ψ
  rw [sum_nontrivial ψ hψ] at h
  linear_combination h

private theorem norm_character {U : Type*} [Group U] [Fintype U] (ψ : U →* ℂ) (x : U) :
    ‖ψ x‖ = 1 :=
  ((AddChar.toMonoidHomEquiv (A := Additive U) (M := ℂ)).symm ψ).norm_apply (Additive.ofMul x)

variable {P : ℕ}

noncomputable def forbidden (u : (ZMod P)ˣ) : Finset (ZMod P)ˣ := {1, -1, u, -u}

private theorem one_ne_neg_one (hP : 17 ≤ P) : (1 : (ZMod P)ˣ) ≠ -1 := by
  intro h
  have he : (1 : ZMod P) = -1 := congrArg (fun x : (ZMod P)ˣ => (x : ZMod P)) h
  have hTwo : (2 : ZMod P) = 0 := calc
    _ = (1 : ZMod P) + 1 := by norm_num
    _ = (1 : ZMod P) + -1 := congrArg (fun y : ZMod P => (1 : ZMod P) + y) he
    _ = 0 := by simp
  have hDvd : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp (by simpa using hTwo)
  have hLe := Nat.le_of_dvd (by decide : 0 < 2) hDvd
  omega

private theorem neg_one_mul_unit (v : (ZMod P)ˣ) : (-1 : (ZMod P)ˣ) * v = -v := by
  apply Units.ext
  simp

variable [Fact P.Prime]

private theorem card_units_lower (hP : 17 ≤ P) : 16 ≤ Fintype.card (ZMod P)ˣ := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : P.Prime)]
  omega

private theorem choose_negative (hP : 17 ≤ P) (χ : (ZMod P)ˣ →* ℂ) (hχ : χ ≠ 1)
    (hχ2 : χ ^ 2 = 1) : ∃ u : (ZMod P)ˣ, χ u = -1 ∧ u ≠ 1 ∧ u ≠ -1 := by
  have hChoice (x : (ZMod P)ˣ) : χ x = 1 ∨ χ x = -1 := by
    have hSquare : (χ x) ^ 2 = 1 := congrArg (fun ψ : (ZMod P)ˣ →* ℂ => ψ x) hχ2
    have hZero : (χ x - 1) * (χ x + 1) = 0 := by linear_combination hSquare
    exact (mul_eq_zero.mp hZero).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  obtain ⟨x, hx⟩ := exists_ne_one χ hχ
  have hxNeg := (hChoice x).resolve_left hx
  by_cases hxOne : x = -1
  · let A : Finset (ZMod P)ˣ := {1, -1}
    have hCard : A.card = 2 := by
      unfold A
      rw [Finset.card_insert_of_notMem (by simpa using one_ne_neg_one hP), Finset.card_singleton]
    have hSize : 0 < Aᶜ.card := by
      rw [Finset.card_compl, hCard]
      have hN := card_units_lower hP
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hSize
    have hv' : v ≠ 1 ∧ v ≠ -1 := by simpa [A] using hv
    rcases hChoice v with hvPos | hvNeg
    · refine ⟨-v, ?_, ?_, ?_⟩
      · rw [← neg_one_mul_unit v, map_mul, hvPos, mul_one, ← hxOne, hxNeg]
      · intro he
        exact hv'.2 (by simpa using congrArg Neg.neg he)
      · intro he
        exact hv'.1 (by simpa using congrArg Neg.neg he)
    · exact ⟨v, hvNeg, hv'.1, hv'.2⟩
  · exact ⟨x, hxNeg, fun he => hx (by simp [he]), hxOne⟩

theorem exists_balanced (hP : 17 ≤ P) (χ : (ZMod P)ˣ →* ℂ) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    ∃ u : (ZMod P)ˣ, χ u = -1 ∧ u ≠ 1 ∧ u ≠ -1 ∧
      (forbidden u).card = 4 ∧
      (∑ v ∈ forbidden u, χ v) = 0 ∧ (∑ v ∈ (forbidden u)ᶜ, χ v) = 0 ∧
      (∀ ψ : (ZMod P)ˣ →* ℂ, ψ ≠ 1 → ‖∑ v ∈ (forbidden u)ᶜ, ψ v‖ ≤ 4) ∧
      (3 / 4 : ℝ) * Fintype.card (ZMod P)ˣ ≤ ((forbidden u)ᶜ.card : ℝ) := by
  obtain ⟨u, hu, hu1, huN⟩ := choose_negative hP χ hχ hχ2
  have h1 := one_ne_neg_one hP
  have hNu1 : -u ≠ 1 := fun h => huN (by simpa using congrArg Neg.neg h)
  have hNuN : -u ≠ -1 := fun h => hu1 (by simpa using congrArg Neg.neg h)
  have huNu : u ≠ -u := by
    intro he
    exact h1 (mul_right_cancel (by rw [one_mul, neg_one_mul_unit]; exact he))
  have hi1 : (1 : (ZMod P)ˣ) ∉ ({-1, u, -u} : Finset (ZMod P)ˣ) := by
    simp [h1, hu1.symm, hNu1.symm]
  have hi2 : (-1 : (ZMod P)ˣ) ∉ ({u, -u} : Finset (ZMod P)ˣ) := by
    simp [huN.symm, hNuN.symm]
  have hi3 : u ∉ ({-u} : Finset (ZMod P)ˣ) := by simp [huNu]
  have hCard : (forbidden u).card = 4 := by
    unfold forbidden
    rw [Finset.card_insert_of_notMem hi1, Finset.card_insert_of_notMem hi2,
      Finset.card_insert_of_notMem hi3, Finset.card_singleton]
  have hSum : (∑ v ∈ forbidden u, χ v) = 0 := by
    unfold forbidden
    rw [Finset.sum_insert hi1, Finset.sum_insert hi2, Finset.sum_insert hi3, Finset.sum_singleton,
      ← neg_one_mul_unit u, map_mul, hu, map_one]
    ring
  refine ⟨u, hu, hu1, huN, hCard, hSum, ?_, ?_, ?_⟩
  · rw [sum_compl_nontrivial (forbidden u) χ hχ, hSum, neg_zero]
  · intro ψ hψ
    rw [sum_compl_nontrivial (forbidden u) ψ hψ, norm_neg]
    calc
      _ ≤ ∑ v ∈ forbidden u, ‖ψ v‖ := norm_sum_le _ _
      _ = _ := by simp [norm_character, hCard]
  · have hN := card_units_lower hP
    have hAdd : (forbidden u)ᶜ.card + 4 = Fintype.card (ZMod P)ˣ := by
      rw [Finset.card_compl, hCard]
      omega
    have hAddR : ((forbidden u)ᶜ.card : ℝ) + 4 = Fintype.card (ZMod P)ˣ := by
      exact_mod_cast hAdd
    have hNR : (16 : ℝ) ≤ Fintype.card (ZMod P)ˣ := by exact_mod_cast hN
    linarith only [hAddR, hNR]

end RigidTwo.SieveBalance
end

/- Upstream section SieveExceptional. -/
section
open scoped BigOperators Classical
open RigidTwo.SieveCrt RigidTwo.SievePrimitive RigidTwo.SieveMask

namespace RigidTwo.SieveExceptional

variable {P q : ℕ} [NeZero P] [NeZero q]

set_option maxHeartbeats 630000 in
theorem unique (hc : P.Coprime q) {x y : U (P*q)}
    (hp : ZMod.unitsMap (dvd_mul_right P q) x = ZMod.unitsMap (dvd_mul_right P q) y)
    (hq : ZMod.unitsMap (dvd_mul_left q P) x = ZMod.unitsMap (dvd_mul_left q P) y) :
    x = y := by
  let a := (x : ZMod (P*q)).val
  let b := (y : ZMod (P*q)).val
  have ha : (x : ZMod (P*q)) = a := (ZMod.natCast_zmod_val _).symm
  have hb : (y : ZMod (P*q)) = b := (ZMod.natCast_zmod_val _).symm
  have he (m : ℕ) (h : m ∣ P*q) (hh : ZMod.unitsMap h x = ZMod.unitsMap h y) :
      a ≡ b [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff a b m).mp
    rw [← reduce h _ ha,hh,reduce h _ hb]
  apply Units.ext
  rw [ha,hb,ZMod.natCast_eq_natCast_iff,← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨he _ _ hp,he _ _ hq⟩

set_option maxHeartbeats 630000 in
theorem component (hp : P.Prime) (hc : P.Coprime q)
    (χ : DirichletCharacter ℂ (P*q)) (hi : χ.IsPrimitive) (hχ : χ^2 = 1) :
    ∃ ψ : U P →* ℂ, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∀ x : U (P*q), ZMod.unitsMap (dvd_mul_left q P) x = 1 →
        χ x = ψ (ZMod.unitsMap (dvd_mul_right P q) x)⁻¹ := by
  choose f hf hg using fun y : U P => combine hc y⁻¹ 1
  have h1 : f 1 = 1 := unique hc (by rw [hf,inv_one,map_one]) (by rw [hg,map_one])
  have hm (x y) : f (x*y) = f x * f y :=
    unique hc (by rw [hf,map_mul,hf,hf,mul_inv]) (by rw [hg,map_mul,hg,hg,one_mul])
  let ψ : U P →* ℂ := {
    toFun := fun y => χ (f y)
    map_one' := by rw [h1,Units.val_one,map_one]
    map_mul' := fun x y => by rw [hm,Units.val_mul,map_mul]
  }
  have he (x : U (P*q)) (hx : ZMod.unitsMap (dvd_mul_left q P) x = 1) :
      χ x = ψ (ZMod.unitsMap (dvd_mul_right P q) x)⁻¹ := by
    change χ x = χ ↑(f _)
    rw [show f (ZMod.unitsMap (dvd_mul_right P q) x)⁻¹ = x from
      unique hc (by rw [hf,inv_inv]) (by rw [hg,hx])]
  refine ⟨ψ,?_,?_,he⟩
  · have hd : P ∣ P*q := dvd_mul_right _ _
    obtain ⟨x,hx,hne⟩ :=
      (PrimitiveSupport.isPrimitive_iff_prime_kernel_witnesses χ).mp hi P hp hd
    have hu : ZMod.unitsMap (dvd_mul_left q P) x = 1 := by
      have hh : P*q / P = q := Nat.mul_div_cancel_left _ hp.pos
      have heq : ∀ (m : ℕ) (hm : m ∣ P*q), m = q → ZMod.unitsMap hm x = 1 →
          ZMod.unitsMap (dvd_mul_left q P) x = 1 := by
        intro m hm hm'
        subst m
        exact id
      exact heq _ _ hh hx
    intro hh
    exact hne ((he x hu).trans (by rw [hh]; rfl))
  · apply DFunLike.ext
    intro y
    have hh := congrArg (fun ξ : DirichletCharacter ℂ (P*q) => ξ (f y)) hχ
    simpa [pow_two,ψ,MulChar.mul_apply] using hh

end RigidTwo.SieveExceptional
end

/- Upstream section SieveCancel. -/
section
open scoped BigOperators Classical
open RigidTwo.SieveCrt RigidTwo.SievePrimitive RigidTwo.SieveMask RigidTwo.SieveExceptional

namespace RigidTwo.SieveCancel

set_option maxHeartbeats 600000 in
theorem transit {m n d : ℕ} (ha : m ∣ n) (hb : n ∣ d) (x : U d) :
    ZMod.unitsMap ha (ZMod.unitsMap hb x) = ZMod.unitsMap (ha.trans hb) x := by
  rw [← MonoidHom.comp_apply,ZMod.unitsMap_comp]

set_option maxHeartbeats 600000 in
theorem single {P q : ℕ} [Fact P.Prime] [NeZero q] (hp : 17 ≤ P) (hc : P.Coprime q)
    (χ : DirichletCharacter ℂ (P*q)) (hi : χ.IsPrimitive) (hχ : χ^2 = 1) :
    ∃ C : Finset (U P), 1 ∉ C ∧ -1 ∉ C ∧ (3/4:ℝ) * Nat.totient P ≤ C.card ∧
      Cancel C (fun i => i = ⟨P*q,χ⟩) := by
  obtain ⟨ψ,hne,he,hu⟩ := component (Fact.out : P.Prime) hc χ hi hχ
  obtain ⟨u,_,_,_,_,_,hs,_,hsize⟩ := SieveBalance.exists_balanced hp ψ hne he
  refine ⟨(SieveBalance.forbidden u)ᶜ,by simp [SieveBalance.forbidden],
    by simp [SieveBalance.forbidden],?_,?_⟩
  · simpa only [U,ZMod.card_units_eq_totient] using hsize
  rintro m _ i rfl hd f hf hg
  change P*q ∣ P*m at hd
  have hd' : q ∣ m := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos P) hd
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) hs
  have h1 : ZMod.unitsMap (dvd_mul_left q P) (ZMod.unitsMap hd (f y)) = 1 := by
    rw [transit]
    have h2 := congrArg (ZMod.unitsMap hd') (hg y)
    rw [transit,map_one] at h2
    exact h2
  change χ (ZMod.unitsMap hd (f y)) = ψ y
  rw [hu _ h1,transit,hf,inv_inv]

end RigidTwo.SieveCancel
end

/- Upstream section SieveRaw. -/
section
open scoped BigOperators Classical
open RigidTwo.SieveCrt RigidTwo.SievePrimitive RigidTwo.SieveMask RigidTwo.SieveScreen

namespace RigidTwo.SieveRaw

variable {P : ℕ} {C : Finset (U P)} {except : Packet → Prop} {T : Finset ℕ}
    {w : ℕ → ℝ} {M : ℝ}

set_option maxHeartbeats 560000 in
structure Balanced (C : Finset (U P)) (except : Packet → Prop) : Prop where
  cancel : Cancel C except
  omitSigns : P.Prime → 1 ∉ C ∧ -1 ∉ C
  density : (3/4:ℝ) * Nat.totient P ≤ C.card

set_option maxHeartbeats 560000 in
theorem trivial : Balanced (Finset.univ : Finset (U 1)) (fun _ => False) := by
  refine ⟨fun _ _ _ h => False.elim h,fun h => False.elim (Nat.not_prime_one h),?_⟩
  rw [Finset.card_univ,ZMod.card_units_eq_totient,Nat.totient_one]
  norm_num

set_option maxHeartbeats 560000 in
theorem single {q : ℕ} [Fact P.Prime] [NeZero q] (hp : 17 ≤ P) (hc : P.Coprime q)
    (χ : DirichletCharacter ℂ (P*q)) (hi : χ.IsPrimitive) (hχ : χ^2 = 1) :
    ∃ C : Finset (U P), Balanced C (fun i => i = ⟨P*q,χ⟩) := by
  obtain ⟨C,h1,h2,hs,hz⟩ := SieveCancel.single hp hc χ hi hχ
  exact ⟨C,hz,fun _ => ⟨h1,h2⟩,hs⟩

set_option maxHeartbeats 560000 in
theorem raw (hc : Balanced C except) (hm : 0 < M) (hw : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ M)
    (ht : ∀ a ∈ T, w a ≠ 0 → a.Prime) : Raw T P (masked C w) M := by
  refine ⟨hm,?_,?_⟩
  · intro a ha
    unfold masked
    split
    · exact hw a ha
    · exact ⟨le_rfl,hm.le⟩
  intro a ha hh
  unfold masked at hh
  split at hh
  · next hu =>
    have hp := ht a ha hh.ne'
    refine ⟨hp,?_⟩
    intro hP hd
    letI : Fact P.Prime := ⟨hP⟩
    obtain ⟨x,hx,he⟩ := hu
    have hz : ((a^2-1 : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub (one_le_pow₀ hp.one_le), Nat.cast_pow, Nat.cast_one, ← he,sub_eq_zero] at hz
    rcases sq_eq_one_iff.mp hz with h | h
    · exact (hc.omitSigns hP).1 ((show x = 1 from Units.ext h) ▸ hx)
    · exact (hc.omitSigns hP).2 ((show x = -1 from Units.ext h) ▸ hx)
  · exact False.elim (lt_irrefl _ hh)

end RigidTwo.SieveRaw
end

/- Upstream section SieveInput. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.SieveCrt RigidTwo.SievePrimitive RigidTwo.SieveMask
open RigidTwo.SieveShape RigidTwo.SieveMain RigidTwo.SieveSpectral RigidTwo.SieveAverage
open RigidTwo.SieveRaw RigidTwo.SieveGeometry RigidTwo.HitDesign RigidTwo.MasterAverage RigidTwo.SieveSample

namespace RigidTwo.SieveInput

variable {ι : Type*} [Fintype ι] {d P z N E L n Y : ℕ} (G : Pool ι d)
    {T B Q S : Finset ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w : ℕ → ℝ} {e t M : ℝ} {except : Packet → Prop} {C : Finset (U P)}

set_option maxHeartbeats 630000 in
theorem restrict (h : Data T S P d z w) (hs : Q ⊆ S) : Data T Q P d z w := by
  have hd : modulus Q ∣ modulus S := Finset.prod_dvd_prod_of_subset _ _ _ hs
  refine ⟨fun p hp => h.primes p (hs hp),h.hp,h.pd,h.pq.of_dvd_right hd,
    h.dq.of_dvd_right hd,h.small,?_⟩
  intro a ha hw
  obtain ⟨hp,hl,hP,hc,hq⟩ := h.supp a ha hw
  exact ⟨hp,hl,hP,hc,hq.of_dvd_right hd⟩

set_option maxHeartbeats 630000 in
theorem supply [NeZero d] [NeZero P] (A : ℕ) (hz : 1 < z)
    (h : Data T G.S P d z w) (hc : Balanced C except)
    (hM : 0 < M) (hw : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ M)
    (hn : (P*d^2) * G.X^G.K * max (z^441) G.X ≤ N)
    (hu : ∀ i ∈ I, 0 ≤ u i) (he : 0 ≤ e) (ht : 0 < t)
    (hi : ∀ i ∈ I, feasible (P*d^2) i.1) (hb : ∀ j ∈ B, feasible (P*d^2) j)
    (hr : RawBound T w (P*d^2) N I u B e except)
    (hm : budget (P*d^2) I Sigma.fst (fun i => (factor z + G.K) / t * u i) +
      budget (P*d^2) B id (fun _ => (↑(z^441 : ℕ) : ℝ)) ≤ 1/100)
    (hg : ∀ Q ⊆ G.S, Q.card ≤ G.K →
      Terms P d z G.K G.z E L n Y Q C (∑ a ∈ T, w a) e t M) :
    99/100 ≤ chance G.S G.p (event G T z E A L n Y) := by
  have hd : SievePaid.small ∣ P*d^2 :=
    dvd_mul_of_dvd_right (h.small.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
  have hv := raw hc hM hw (fun a ha hne => (h.supp a ha hne).1)
  have hw' (a) (ha : a ∈ T) := (hw a ha).1
  refine SieveSupply.supply G (h := C.card) h.small hz
    (mul_pos (NeZero.pos P) (pow_pos (NeZero.pos d) _)) hd hw' hv hu he ht hi hb hr hm ?_
  intro Q hs hk
  exact geometry A (restrict h hs) hc.cancel G.hz G.hX.le
    (fun p hp => (G.hs p (hs hp)).1) (fun p hp => (G.hs p (hs hp)).2)
    hk hn hz hw' he (hg Q hs hk)

end RigidTwo.SieveInput
end

/- Upstream section SieveHigh. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace RigidTwo.SieveHigh

variable {ι : Type*} [Fintype ι]

theorem count_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset ℕ) {Q : ℕ} (hS : ∀ m ∈ S, 0 < m ∧ m ≤ Q)
    (t : ι → ℂ) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      H ≤ ‖∑ i, t i * χ (b i : ZMod m)‖) :
    (S.card : ℝ) * (H ^ j) ^ 2 ≤ (∑ i, ‖t i‖ ^ 2) ^ j * j.factorial *
      (↑(x ^ j + 1 : ℕ) + S.card * ((Q:ℝ) ^ 2)) := by
  choose χ hprim hχ using fun a : S => hlarge a.val a.property
  let f (a : S) : ℕ →* ℂ :=
    { toFun := fun n => χ a (n : ZMod a.val)
      map_one' := by simp
      map_mul' := by intros; rw [Nat.cast_mul, map_mul] }
  have nz (a : S) : NeZero a.val := ⟨(hS _ a.property).1.ne'⟩
  have hn (a : S) (_ : a ∈ Finset.univ) (n : ℕ) : ‖f a n‖ ≤ 1 := by
    letI := nz a
    exact (χ a).norm_le_one _
  have pairs (a : S) (_ : a ∈ Finset.univ) (d : S) (_ : d ∈ Finset.univ) (had : a ≠ d) :
      ‖∑ n ∈ Finset.range (x ^ j + 1), f a n * conj (f d n)‖ ≤ (Q:ℝ) ^ 2 := by
    letI := nz a
    letI := nz d
    refine (PrimitivePair.partial_le (χ a) (χ d) (hprim a) (hprim d)
      (fun he => had (Subtype.ext he)) _).trans ?_
    rw [← Nat.cast_pow,pow_two]
    exact Nat.cast_le.mpr (Nat.mul_le_mul (hS a a.property).2 (hS d d.property).2)
  simpa only [Finset.card_univ, Fintype.card_coe] using
    SieveMoment.count_le b hinj hp hx Finset.univ f t j hH
      (by positivity : 0 ≤ (Q:ℝ) ^ 2) (fun a _ => hχ a) hn pairs

theorem band {T S : Finset ℕ} {x Q : ℕ} {w : ℕ → ℝ} {e : ℝ}
    (hp : MasterCrt.Primes T) (hx : ∀ a ∈ T, a ≤ x) (hX : 0 < x)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ Q) (he : 0 < e)
    (hl : ∀ n ∈ S, ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
      e < ‖SievePrimitive.sum T w ⟨n,χ⟩‖)
    (j : ℕ) (hj : Q^3 ≤ x^j) :
    (S.card:ℝ) ≤ (∑ a ∈ T, (w a)^2)^j * j.factorial * (3*(x:ℝ)^j) / (e^j)^2 := by
  let t (a : T) : ℂ := w a
  have hh (n) (hn : n ∈ S) : ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
      e ≤ ‖∑ i : T, t i * χ (i.val : ZMod n)‖ := by
    obtain ⟨χ,hχ,h⟩ := hl n hn
    refine ⟨χ,hχ,?_⟩
    have heq : (∑ i : T, t i * χ (i.val : ZMod n)) = SievePrimitive.sum T w ⟨n,χ⟩ :=
      Finset.sum_attach T (fun a => (w a:ℂ) * χ (a : ZMod n))
    rw [heq]
    exact h.le
  have ht : (∑ i : T, ‖t i‖ ^ 2) = ∑ a ∈ T, (w a)^2 := by
    simp only [t,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact Finset.sum_attach T (fun a => (w a)^2)
  have h := count_le (fun a : T => a.val) Subtype.val_injective
    (fun a => hp _ a.property) (fun a => hx _ a.property) S hs t j he.le hh
  rw [ht] at h
  have hc : S.card ≤ Q := by
    have hu : S ⊆ Finset.Icc 1 Q := fun n hn => Finset.mem_Icc.mpr (hs n hn)
    simpa [Nat.card_Icc] using Finset.card_le_card hu
  have hv : x^j + 1 + S.card * Q^2 ≤ 3 * x^j := by
    have hh' : S.card * Q^2 ≤ x^j :=
      (Nat.mul_le_mul_right _ hc).trans (by rw [← pow_succ']; exact hj)
    have := pow_pos hX j
    omega
  apply (le_div_iff₀ (by positivity)).mpr
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (by positivity))

end RigidTwo.SieveHigh
end

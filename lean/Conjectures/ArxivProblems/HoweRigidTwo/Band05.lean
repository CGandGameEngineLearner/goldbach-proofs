import Conjectures.ArxivProblems.HoweRigidTwo.Trial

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


/- Upstream section MasterRestriction. -/
section
namespace RigidTwo.MasterRestriction

open NeighbourClass OldQuotient LocalPrescription

noncomputable def restrictChar {W p : ℕ} (a : (ZMod p)ˣ →* (ZMod W)ˣ) :
    Char W →* Char p where
  toFun ν := pull a ν
  map_one' := by
    apply DFunLike.ext
    intro z
    rfl
  map_mul' _ _ := by
    apply DFunLike.ext
    intro z
    rfl

theorem restrict_eq {ι : Type} {W Q : ℕ} (j : ι → ℕ)
    (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (ν : Char Q) (i : ι)
    (h : left.comp (α (j i)) = axis ρ i) :
    restrictChar (α (j i)) (pull left ν) = localChar ρ i ν := by
  apply DFunLike.ext
  intro z
  change ν (Additive.ofMul ((left.comp (α (j i))) z.toMul)) =
    ν (Additive.ofMul (axis ρ i z.toMul))
  rw [h]

theorem restrict_one {W Q p : ℕ} (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (a : (ZMod p)ˣ →* (ZMod W)ˣ) (ν : Char Q) (h : left.comp a = 1) :
    restrictChar a (pull left ν) = 1 := by
  apply DFunLike.ext
  intro z
  change ν (Additive.ofMul ((left.comp a) z.toMul)) = 1
  rw [h]
  exact ν.map_zero_eq_one

theorem split_eval {W P Q : ℕ} (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (right : (ZMod P)ˣ →* (ZMod Q)ˣ) (ν : Char Q) (x : (ZMod W)ˣ) (y : (ZMod P)ˣ) :
    ν (Additive.ofMul (left x * right y)) =
      pull left ν (Additive.ofMul x) * pull right ν (Additive.ofMul y) :=
  ν.map_add_eq_mul (Additive.ofMul (left x)) (Additive.ofMul (right y))

end RigidTwo.MasterRestriction
end

/- Upstream section MasterRecord. -/
section
open scoped BigOperators Classical
namespace RigidTwo.MasterRecord

open NeighbourClass LocalPrescription MasterRestriction MasterSupport MasterEnergy
open MasterShortage MasterThinning

set_option maxHeartbeats 440000 in
abbrev Ch := NeighbourClass.Char

set_option maxHeartbeats 440000 in
structure Word (W d P : ℕ) (R : ℕ → ℕ) where
  high : Finset ℕ
  full : Finset ℕ
  tag : ℕ
  main : Ch W
  common : Ch d × Ch P
  extra : Ch (R tag)

variable {W d P : ℕ} {R : ℕ → ℕ}

set_option maxHeartbeats 440000 in
noncomputable def readLast {m : ℕ} (x : (ZMod m)ˣ) : Ch m →* ℂ where
  toFun χ := χ (Additive.ofMul x)
  map_one' := rfl
  map_mul' _ _ := rfl

set_option maxHeartbeats 440000 in
def valid (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (t : ℕ) (e : ℝ)
    (w : Word W d P R) : Prop :=
  (∀ p ∈ w.high, t ≤ orderOf (restrictChar (α p) w.main)) ∧
  (∀ p ∉ w.full, restrictChar (α p) w.main = 1) ∧
  (∑ j ∈ F, ‖w.main (Additive.ofMul (b j)) *
    (readPair u v j w.common * readLast (r w.tag j) w.extra) - 1‖) ≤ e

set_option maxHeartbeats 440000 in
def tags (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (t : ℕ) (e : ℝ)
    (X : Finset ℕ) (D l : ℕ) (selected : Finset ℕ) (a : ℕ) : Prop :=
  ∃ w : Word W d P R, MasterSupport.Eligible Word.high Word.full Word.tag
    (valid F b u v r α t e) X D l a w ∧ w.high ⊆ selected

variable {Ω : Type*} [NeZero W]

set_option maxHeartbeats 440000 in
theorem scarce_records (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    {B D m h s t A : ℕ} {e : ℝ} (hR : 0 < A) (hF : ∀ a, Fintype.card (Ch (R a)) ≤ A)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F)
    (M : Finset ℕ) (Ω₀ : Finset Ω) (T : Finset ℕ)
    (selected : Ω → Finset ℕ) (p : ℕ → ℝ) (w : Ω → ℝ)
    {l N k : ℕ} {ρ q₀ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ q₀)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (hw : DominatedThinning M Ω₀ selected p w)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ Ω₀, w ω) - ((h*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * q₀)
    (hNeed : B ^ h * m ≤ (B - D) ^ h * N)
    (hscarce : (Fintype.card (Ch d × Ch P) * A ^ s) *
      (Finset.univ.filter fun ψ : Ch W =>
        (Fintype.card ↥F : ℝ) ≤ 2 * ‖characterSum (fun j : ↥F => b j) ψ‖).card < t ^ (h * s)) :
    ∃ ω ∈ Ω₀, ∃ X : Finset ℕ, X.card < h*s ∧ (X ∩ selected ω).card ≤ k ∧
      ((T.filter (tags F b u v r α t e X D l (selected ω))).card : ℝ) < q₀ := by
  have hi : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
    Subsingleton.elim (α := DecidableEq ℕ) _ _
  rw [← hi]
  unfold tags
  refine exists_shortage (G := (ZMod W)ˣ) (ι := ↥F) (α := Word W d P R)
    (F := fun a => Ch (R a)) (H := Ch d × Ch P) (K := fun p => Ch p)
    (fun j => b j) Word.high Word.full Word.tag (valid F b u v r α t e)
    Word.main (fun _ => 1) (fun j => readPair u v j)
    (fun j a => readLast (r a j)) Word.common Word.extra (fun p => restrictChar (α p))
    hR hF hB hD hbin (fun _ hx => hx.1) (fun _ hx => hx.2.1)
    (fun _ _ => norm_one) ?_ ?_ hsmall M Ω₀ T selected p w hρ hρ1 hq hp hw
    hLower hNeed hscarce
  · intro x _ j
    change ‖x.common.1 (Additive.ofMul (u j)) * x.common.2 (Additive.ofMul (v j)) *
      x.extra (Additive.ofMul (r x.tag j))‖ = 1
    rw [norm_mul, norm_mul, x.common.1.norm_apply, x.common.2.norm_apply, x.extra.norm_apply,
      one_mul, one_mul]
  · intro x hx
    simp only [one_mul]
    change (∑ j ∈ F.attach, ‖x.main (Additive.ofMul (b j)) *
        (readPair u v j x.common * readLast (r x.tag j) x.extra) - 1‖) ≤ e
    rw [Finset.sum_attach F (fun j => ‖x.main (Additive.ofMul (b j)) *
        (readPair u v j x.common * readLast (r x.tag j) x.extra) - 1‖)]
    exact hx.2.2

end RigidTwo.MasterRecord
end

/- Upstream section NeighbourSupport. -/
section
open scoped BigOperators Classical
namespace RigidTwo.NeighbourSupport

open NeighbourClass NeighbourProduct NeighbourFullNeighbours
open LocalImage LocalPrescription OldPowerImage OldProjection

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] {d Q : ℕ}

set_option maxHeartbeats 420000 in
noncomputable def mass (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (ν : NeighbourClass.Char Q) : ℕ :=
  ∏ i, orderOf (localChar ρ i ν)

set_option maxHeartbeats 420000 in
def pureLarge (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (b : ℝ) (H : ℕ) : Prop :=
  ∃ (ψ : NeighbourClass.Char d) (ν : NeighbourClass.Char Q),
    (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
      ≤ b ∧ H < mass ρ ν

set_option maxHeartbeats 420000 in
def supported (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    {R : ℕ} (r : ℕ → (ZMod R)ˣ) (b : ℝ) (H : ℕ) : Prop :=
  ∃ (ψ : NeighbourClass.Char d) (ν : NeighbourClass.Char Q) (χ : NeighbourClass.Char R),
    (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
       χ (Additive.ofMul (r j))‖ ^ 2) ≤ b ∧ H < mass ρ ν

variable [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)] [NeZero d] [NeZero Q]

set_option maxHeartbeats 420000 in
def primeLists (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B T : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (R : ℕ → ℕ) [∀ a, NeZero (R a)] (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (t E _L W total : ℕ) (p _q e : ℝ) : Prop :=
  let q := 1 - (1-p)^(oddPart E)
  0 < E ∧ 0 < p ∧ p ≤ 1/2 ∧ 0 < q ∧ q < 1 ∧ (E : ℝ)^2 * e ≤ B.card ∧
  ∀ (m : ι → ℕ), (∀ i, 0 < m i) → (∏ i, m i) ≤ W^2 →
    let K := localImage ρ m
    (powerImage K E).index ≤ W^2 * Nat.card {z : (ZMod Q)ˣ // z ^ E = 1} →
    Real.log (Fintype.card (oldGroup (ZMod d)ˣ K E) : ℝ) < p * B.card / 10 ∧
    ∀ g : oldGroup (ZMod d)ˣ K E,
      (∃ J ⊆ B, Odd J.card ∧ (∏ i ∈ J, labels K E u v i) = g) →
      ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U,
        (∀ i ∈ B, (r a i : ZMod (R a)) = i) ∧ Eligible B t a (R a) K E (g ^ oddPart E) ∧
        Symbols.Clean B (labels K E u v) (r a) ∧ Gap B p q e E (R a) K d

set_option maxHeartbeats 420000 in
theorem witness_or_support (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B T : Finset ℕ) (t : ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (R : ℕ → ℕ) [∀ a, NeZero (R a)] (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (hu : ∀ i ∈ B, (u i : ZMod d) = i) (hv : ∀ i ∈ B, (v i : ZMod Q) = i)
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1)
    (E M : ℕ) (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) (hL : E ∣ L)
    (hPaid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ L)
    (hLabel : 2 ^ (Monoid.exponent (ZMod Q)ˣ).factorization 2 ∣ L)
    (e b : ℝ) (he : 0 ≤ e) (heb : e ≤ b) (N W H n z : ℕ)
    (hN : (∏ i, Nat.card (AddChar (Additive (G i)) ℂ)) ≤ 2 ^ N)
    (hscale : (N : ℝ)^2 * ((E : ℝ)^2 * e) ≤ b)
    (hn : n ≤ T.card)
    (hgap : ∀ (ψ : NeighbourClass.Char d) (ν : NeighbourClass.Char Q),
      (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
        ≤ b → mass ρ ν ≤ W ∨ H < mass ρ ν)
    (htest : ¬ pureLarge ρ B u v b H →
      ∃ Z : Finset ℕ, Z.card ≤ z ∧ ∀ a ∈ T, a ∉ Z →
        ∀ (ψ : NeighbourClass.Char d) (ν : NeighbourClass.Char Q)
          (χ : NeighbourClass.Char (R a)),
        (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
          χ (Additive.ofMul (r a j))‖ ^ 2) < e → M < orderOf χ → H < mass ρ ν)
    (hsieve : primeLists ρ B T u v R r t E L W (n+z) p q e) :
    (∃ a ∈ T, ∃ A ⊆ B, ProductWitness A {a} t d Q) ∨
      ∃ U ⊆ T, n ≤ U.card ∧ ∀ a ∈ U, supported ρ B u v (r a) b H := by
  by_cases hpure : pureLarge ρ B u v b H
  · obtain ⟨ψ, ν, hnear, hbig⟩ := hpure
    refine Or.inr ⟨T, Finset.Subset.rfl, hn, fun a _ => ⟨ψ, ν, 1, ?_, hbig⟩⟩
    simpa only [AddChar.one_apply, mul_one] using hnear
  obtain ⟨Z, hz, hmix⟩ := htest hpure
  obtain ⟨m, hmpos, hprod, hpureK, hindex⟩ :=
    prescribe ρ B u v _ (mul_nonneg (sq_nonneg (E : ℝ)) he) N W E hN (by
      intro ψ ν hψ
      have hh := hψ.trans hscale
      exact (hgap ψ ν hh).resolve_right (fun h => hpure ⟨ψ, ν, hh, h⟩))
  obtain ⟨hE, hp', hp2, hq', hq1', hsize', lists⟩ := hsieve
  obtain ⟨hlog, chooseList⟩ := lists m hmpos hprod hindex
  obtain ⟨g, hrep, htrial⟩ :=
    class_or_mixed B t u v (localImage ρ m) hu hv hB hOld
      ((by decide : 8 ∣ 8 * 3 * 5 * 7 * 11 * 13).trans hd) p hp' hp2 E M hE hm
      rfl hq' hq1' e hsize' hpureK hlog
  obtain ⟨U, hU, hsize, hall⟩ := chooseList g hrep
  refine or_iff_not_imp_left.mpr fun hno => ⟨U \ Z, (Finset.sdiff_subset.trans hU), ?_, ?_⟩
  · have hh := Finset.le_card_sdiff Z U
    omega
  · intro a ha
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hr, hel, hclean, hnum⟩ := hall a hin
    rcases htrial a (R a) (r a) hr hel hclean hnum with hw | ⟨ψ, ν, χ, hnear, ho⟩
    · exact (hno ⟨a, hU hin, hw⟩).elim
    · exact ⟨ψ, ν, χ, hnear.le.trans heb, hmix a (hU hin) hout ψ ν χ hnear ho⟩

end RigidTwo.NeighbourSupport
end

/- Upstream section NeighbourPositions. -/
section
open scoped BigOperators Classical
namespace RigidTwo.NeighbourPositions

open NeighbourSupport LocalPrescription
variable {ι : Type}

theorem many_positions (I : Finset ι) (f : ι → ℕ) {x d l : ℕ}
    (hx : 0 < x) (hd : 0 < d) (hf : ∀ i ∈ I, f i ≤ x)
    (hbig : d ^ I.card * x ^ (l - 1) < ∏ i ∈ I, f i) :
    l ≤ (I.filter fun i => d ≤ f i).card := by
  by_contra! h
  apply hbig.not_ge
  calc
    _ ≤ ∏ i ∈ I, d * (if d ≤ f i then x else 1) := by
      refine Finset.prod_le_prod' fun i hi => ?_
      split
      · exact (hf i hi).trans (Nat.le_mul_of_pos_left _ hd)
      · rw [mul_one]; omega
    _ = d ^ I.card * x ^ (I.filter fun i => d ≤ f i).card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter, Finset.prod_const]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))

theorem restrict_error (B F : Finset ℕ) (hF : F ⊆ B) (w : ℕ → ℂ) {b e : ℝ}
    (he : 0 ≤ e) (hscale : (F.card : ℝ) * b ≤ e^2)
    (h : (∑ j ∈ B, ‖1 - w j‖^2) ≤ b) :
    (∑ j ∈ F, ‖w j - 1‖) ≤ e := by
  have hsub : (∑ j ∈ F, ‖1 - w j‖^2) ≤ b :=
    (Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => sq_nonneg _)).trans h
  have hs : (∑ j ∈ F, ‖w j - 1‖)^2 ≤ e^2 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg F.card)).trans hscale)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, norm_sub_rev (1 : ℂ)]
      using Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun j => ‖1 - w j‖)
  exact le_of_sq_le_sq hs he

variable [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] {d Q R : ℕ}

theorem prefix_positions (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B F : Finset ℕ) (hF : F ⊆ B) (P : Finset ι)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (r : ℕ → (ZMod R)ˣ)
    {b e : ℝ} {x t l H : ℕ} (he : 0 ≤ e) (hscale : (F.card : ℝ) * b ≤ e^2)
    (hx : 0 < x) (ht : 0 < t)
    (hcard : ∀ i, Nat.card (G i) ≤ x)
    (hH : t ^ Fintype.card ι * x ^ (l + P.card - 1) ≤ H)
    (hs : supported ρ B u v r b H) :
    ∃ (ψ : NeighbourClass.Char d) (ν : NeighbourClass.Char Q) (χ : NeighbourClass.Char R),
      (∑ j ∈ F, ‖ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
        χ (Additive.ofMul (r j)) - 1‖) ≤ e ∧
      l ≤ ((Finset.univ.filter fun i => t ≤ orderOf (localChar ρ i ν)) \ P).card := by
  obtain ⟨ψ, ν, χ, hnear, hbig⟩ := hs
  refine ⟨ψ, ν, χ, restrict_error B F hF (fun j =>
    ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
      χ (Additive.ofMul (r j))) he hscale hnear, ?_⟩
  let f := fun i => orderOf (localChar ρ i ν)
  have hf (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : f i ≤ x := by
    exact (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard (localChar ρ i ν))).trans (by
      rw [Nat.card_eq_fintype_card, AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G i ≃ Additive (G i)).symm,
        ← Nat.card_eq_fintype_card]
      exact hcard i)
  have h := many_positions Finset.univ f (l := l + P.card) hx ht hf
    (by rw [Finset.card_univ]; exact hH.trans_lt hbig)
  exact (Nat.le_sub_of_add_le h).trans (Finset.le_card_sdiff P _)

end RigidTwo.NeighbourPositions
end

/- Upstream section MasterTag. -/
section
open scoped BigOperators Classical
namespace RigidTwo.MasterTag

open MasterRestriction MasterRecord NeighbourPositions NeighbourSupport
open OldQuotient LocalPrescription

variable {W d P Q : ℕ} {R : ℕ → ℕ} {ι : Type} [Fintype ι]

set_option maxHeartbeats 440000 in
structure Placement (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (v : ℕ → (ZMod P)ˣ) (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (j : ι → ℕ) (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (y : ℕ → (ZMod Q)ˣ) (X sel : Finset ℕ) (D : ℕ) (I : Finset ι) where
  left : (ZMod W)ˣ →* (ZMod Q)ˣ
  right : (ZMod P)ˣ →* (ZMod Q)ˣ
  full : Finset ℕ
  inj : Function.Injective j
  size : full.card ≤ D
  sub : full ⊆ sel
  avoid : ∀ p ∈ X, p ∉ full
  keep : ∀ i ∉ I, j i ∈ full
  axis_eq : ∀ i ∉ I, left.comp (α (j i)) = axis ρ i
  off : ∀ p ∉ full, left.comp (α p) = 1
  points : ∀ k ∈ F, y k = left (b k) * right (v k)

set_option maxHeartbeats 440000 in
theorem tag_of_support (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (j : ι → ℕ) (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (y : ℕ → (ZMod Q)ˣ) (X sel : Finset ℕ) (D : ℕ) (I : Finset ι)
    [∀ i, NeZero (j i)]
    (pl : Placement F b v α j ρ y X sel D I)
    (B : Finset ℕ) (hF : F ⊆ B)
    {δ e : ℝ} {x t l H a : ℕ} (he : 0 ≤ e) (hscale : (F.card : ℝ) * δ ≤ e^2)
    (hx : 0 < x) (ht : 0 < t)
    (hcard : ∀ i, Nat.card (ZMod (j i))ˣ ≤ x)
    (hH : t ^ Fintype.card ι * x ^ (l + I.card - 1) ≤ H)
    (hs : supported ρ B u y (r a) δ H) :
    tags F b u v r α t e X D l sel a := by
  obtain ⟨ψ, ν, χ, hnear, hbig⟩ :=
    prefix_positions ρ B F hF I u y (r a) he hscale hx ht hcard hH hs
  let S := (Finset.univ.filter fun i => t ≤ orderOf (localChar ρ i ν)) \ I
  let w : Word W d P R := ⟨S.image j, pl.full, a, pull pl.left ν, (ψ, pull pl.right ν), χ⟩
  have hsub : w.high ⊆ pl.full := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact pl.keep i (Finset.mem_sdiff.mp hi).2
  have hsize : l ≤ w.high.card := by
    change l ≤ (S.image j).card
    rw [Finset.card_image_of_injective S pl.inj]
    exact hbig
  refine ⟨w, ⟨⟨?_, ?_, ?_⟩, rfl, hsub, pl.size, pl.avoid, hsize⟩, hsub.trans pl.sub⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hi
    change t ≤ orderOf (restrictChar (α (j i)) (pull pl.left ν))
    rw [restrict_eq j ρ pl.left α ν i (pl.axis_eq i hn)]
    exact (Finset.mem_filter.mp hh).2
  · intro p hp
    exact restrict_one pl.left (α p) ν (pl.off p hp)
  · refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hnear
    intro k hk
    change ‖pull pl.left ν (Additive.ofMul (b k)) *
      (ψ (Additive.ofMul (u k)) * pull pl.right ν (Additive.ofMul (v k)) *
        χ (Additive.ofMul (r a k))) - 1‖ = _
    rw [pl.points k hk, split_eval]
    congr 2
    ac_rfl

end RigidTwo.MasterTag
end

/- Upstream section ShortJoin. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt

namespace RigidTwo.ShortJoin

set_option maxHeartbeats 420000 in
abbrev Family := Finset (Finset ℕ)

set_option maxHeartbeats 420000 in
def inside (A : Family) (S : Finset ℕ) := ∀ U ∈ A, U ⊆ S
set_option maxHeartbeats 420000 in
def level (A : Family) (M : ℕ) := ∀ U ∈ A, modulus U ≤ M
set_option maxHeartbeats 420000 in
def pair (x : Finset ℕ × Finset ℕ) := x.1 ∪ x.2
set_option maxHeartbeats 420000 in
def join (A B : Family) := (A ×ˢ B).image pair
set_option maxHeartbeats 420000 in
noncomputable def eval (A : Family) (g : ℕ → ℝ) := ∑ U ∈ A, ∏ i ∈ U, -g i

variable {S T : Finset ℕ} {A B C D : Family} {M N : ℕ}

set_option maxHeartbeats 420000 in
theorem maps (ha : inside A S) (hb : inside B T) : inside (join A B) (S ∪ T) := by
  intro u hu
  obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  exact Finset.union_subset_union (ha x hx) (hb y hy)

set_option maxHeartbeats 420000 in
private theorem recover (h : Disjoint S T) {x y : Finset ℕ} (hx : x ⊆ S) (hy : y ⊆ T) :
    (x ∪ y) ∩ S = x := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_union]
  exact ⟨fun ⟨hh,hi⟩ => hh.resolve_right (fun hj => Finset.disjoint_left.mp h hi (hy hj)),
    fun hi => ⟨Or.inl hi,hx hi⟩⟩

set_option maxHeartbeats 420000 in
private theorem unique (h : Disjoint S T) {x y u v : Finset ℕ}
    (hx : x ⊆ S) (hy : y ⊆ T) (hu : u ⊆ S) (hv : v ⊆ T) (he : x ∪ y = u ∪ v) :
    x = u ∧ y = v := by
  constructor
  · rw [← recover h hx hy,he,recover h hu hv]
  · rw [← recover h.symm hy hx,Finset.union_comm y x,he,Finset.union_comm u v,
      recover h.symm hv hu]

set_option maxHeartbeats 420000 in
theorem disjoint (h : Disjoint S T)
    (ha : inside A S) (hb : inside B T) (hc : inside C S) (hd : inside D T)
    (he : Disjoint A C ∨ Disjoint B D) : Disjoint (join A B) (join C D) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨⟨u,v⟩,huv,hh⟩ := Finset.mem_image.mp hj
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  obtain ⟨rfl,rfl⟩ := unique h (hc u hu) (hd v hv) (ha x hx) (hb y hy) hh
  exact he.elim (fun e => Finset.disjoint_left.mp e hx hu)
    (fun e => Finset.disjoint_left.mp e hy hv)

set_option maxHeartbeats 420000 in
theorem bound (h : Disjoint S T) (ha : inside A S) (hb : inside B T)
    (hu : level A M) (hv : level B N) : level (join A B) (M*N) := by
  intro i hi
  obtain ⟨⟨x,y⟩,hh,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hh
  have hd := h.mono (ha x hx) (hb y hy)
  change modulus (x ∪ y) ≤ _
  rw [modulus,Finset.prod_union hd]
  exact Nat.mul_le_mul (hu x hx) (hv y hy)

set_option maxHeartbeats 420000 in
theorem product (h : Disjoint S T) (ha : inside A S) (hb : inside B T) (g : ℕ → ℝ) :
    eval (join A B) g = eval A g * eval B g := by
  have hi : Set.InjOn pair ↑(A ×ˢ B) := by
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv hh
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    obtain ⟨rfl,rfl⟩ := unique h (ha x hx) (hb y hy) (ha u hu) (hb v hv) hh
    rfl
  unfold eval join
  rw [Finset.sum_image hi, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => Finset.prod_union (h.mono (ha x hx) (hb y hy))

set_option maxHeartbeats 420000 in
theorem add (h : Disjoint A B) (g : ℕ → ℝ) :
    eval (A ∪ B) g = eval A g + eval B g := Finset.sum_union h

end RigidTwo.ShortJoin
end

/- Upstream section ShortPair. -/
section
open scoped BigOperators Classical
open RigidTwo.ShortJoin

namespace RigidTwo.ShortPair

set_option maxHeartbeats 450000 in
structure Pack (S : Finset ℕ) (M z : ℕ) where
  U : Family
  B : Family
  iu : inside U S
  ib : inside B S
  dis : Disjoint U B
  lu : level U M
  lb : level B (M*z)

variable {S T : Finset ℕ} {M N z : ℕ} (a : Pack S M z) (b : Pack T N z)

set_option maxHeartbeats 450000 in
def lower := a.U ∪ a.B

set_option maxHeartbeats 450000 in
theorem lower_level (hz : 1 ≤ z) : level (lower a) (M*z) := by
  intro u hu
  rcases Finset.mem_union.mp hu with h | h
  · exact (a.lu u h).trans (Nat.le_mul_of_pos_right _ hz)
  · exact a.lb u h

set_option maxHeartbeats 450000 in
def merge (h : Disjoint S T) : Pack (S ∪ T) (M*N) z where
  U := join a.U b.U
  B := join a.B b.U ∪ join a.U b.B
  iu := maps a.iu b.iu
  ib := by
    intro u hu
    exact (Finset.mem_union.mp hu).elim (maps a.ib b.iu u) (maps a.iu b.ib u)
  dis := Finset.disjoint_union_right.mpr
    ⟨ShortJoin.disjoint h a.iu b.iu a.ib b.iu (.inl a.dis),
     ShortJoin.disjoint h a.iu b.iu a.iu b.ib (.inr b.dis)⟩
  lu := bound h a.iu b.iu a.lu b.lu
  lb := by
    intro u hu
    rcases Finset.mem_union.mp hu with h' | h'
    · simpa only [mul_right_comm M z N] using bound h a.ib b.iu a.lb b.lu u h'
    · simpa only [mul_assoc] using bound h a.iu b.ib a.lu b.lb u h'

set_option maxHeartbeats 450000 in
noncomputable def model (S : Finset ℕ) (g : ℕ → ℝ) := ∏ i ∈ S, (1-g i)

set_option maxHeartbeats 450000 in
structure Sandwich (a : Pack S M z) (g : ℕ → ℝ) : Prop where
  pos : 0 ≤ model S g
  hi : model S g ≤ eval a.U g
  lo : eval a.U g - model S g ≤ -eval a.B g

set_option maxHeartbeats 450000 in
def Error (a : Pack S M z) (g : ℕ → ℝ) (e : ℝ) :=
  -eval a.B g ≤ e * eval a.U g

variable {g : ℕ → ℝ} {e f : ℝ}

set_option maxHeartbeats 450000 in
theorem values (h : Disjoint S T) (g : ℕ → ℝ) :
    eval (merge a b h).U g = eval a.U g * eval b.U g ∧
    eval (merge a b h).B g = eval a.B g * eval b.U g + eval a.U g * eval b.B g := by
  refine ⟨product h a.iu b.iu g,?_⟩
  change eval (join a.B b.U ∪ join a.U b.B) g = _
  rw [ShortJoin.add (ShortJoin.disjoint h a.ib b.iu a.iu b.ib (.inl a.dis.symm)),
    product h a.ib b.iu, product h a.iu b.ib]

set_option maxHeartbeats 450000 in
theorem combine (h : Disjoint S T) (ha : Sandwich a g) (hb : Sandwich b g) :
    Sandwich (merge a b h) g := by
  have he : model (S ∪ T) g = model S g * model T g := Finset.prod_union h
  obtain ⟨hu,hv⟩ := values a b h g
  have hA := ha.pos.trans ha.hi
  have hB := hb.pos.trans hb.hi
  refine ⟨he.symm ▸ mul_nonneg ha.pos hb.pos,?_,?_⟩
  · rw [he,hu]
    exact mul_le_mul ha.hi hb.hi hb.pos hA
  · rw [he,hu,hv]
    have h1 := mul_le_mul_of_nonneg_right ha.lo hB
    have h2 := mul_le_mul_of_nonneg_left hb.lo hA
    have h3 := mul_nonneg (sub_nonneg.mpr ha.hi) (sub_nonneg.mpr hb.hi)
    linarith only [h1,h2,h3]

set_option maxHeartbeats 450000 in
theorem errors (h : Disjoint S T) (ha : Sandwich a g) (hb : Sandwich b g)
    (hu : Error a g e) (hv : Error b g f) : Error (merge a b h) g (e+f) := by
  obtain ⟨hU,hB⟩ := values a b h g
  unfold Error at *
  rw [hU,hB]
  linarith only [mul_le_mul_of_nonneg_right hu (hb.pos.trans hb.hi),
    mul_le_mul_of_nonneg_left hv (ha.pos.trans ha.hi)]

set_option maxHeartbeats 450000 in
theorem controls (ha : Sandwich a g) (hu : Error a g e) (he : e < 1) :
    (1-e) * model S g ≤ eval (lower a) g ∧ eval (lower a) g ≤ model S g ∧
    model S g ≤ eval a.U g ∧ eval a.U g ≤ model S g / (1-e) := by
  rw [lower,ShortJoin.add a.dis]
  unfold Error at hu
  refine ⟨?_,by linarith only [ha.lo],ha.hi,(le_div_iff₀ (sub_pos.mpr he)).mpr ?_⟩
  · linarith only [hu,mul_le_mul_of_nonneg_left ha.hi (sub_nonneg.mpr he.le)]
  · linarith only [hu,ha.lo]

end RigidTwo.ShortPair
end

/- Upstream section ShortTail. -/
section
open scoped BigOperators Classical
open Real RigidTwo.ShortBlock RigidTwo.ShortPair

namespace RigidTwo.ShortTail

variable {S : Finset ℕ} {g : ℕ → ℝ}

set_option maxHeartbeats 480000 in
theorem coefficient (r : ℕ) (hg : ∀ i ∈ S, 0 ≤ g i) :
    4^(r+1) * extra S g r ≤ ∏ i ∈ S, (1 + 4*g i) := by
  rw [extra,Finset.mul_sum,Finset.prod_one_add]
  have hsub : S.powersetCard (r+1) ⊆ S.powerset := fun _ h =>
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · refine le_of_eq (Finset.sum_congr rfl fun s hs => ?_)
    rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hs).2]
  · intro s hs _
    exact Finset.prod_nonneg fun i hi => mul_nonneg (by norm_num)
      (hg i (Finset.mem_powerset.mp hs hi))

set_option maxHeartbeats 480000 in
theorem single {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1/2) :
    1+4*x ≤ exp (6*x) * (1-x) := by
  rw [show 6*x = 4*x + 2*x by ring,Real.exp_add,mul_assoc]
  have hh : 1 ≤ exp (2*x) * (1-x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) (by linarith))
    nlinarith
  exact le_trans (by linarith only [Real.add_one_le_exp (4*x)] : 1+4*x ≤ exp (4*x))
    (le_mul_of_one_le_right (Real.exp_pos _).le hh)

set_option maxHeartbeats 480000 in
noncomputable def fee (r : ℕ) := exp 216 / 4^r

set_option maxHeartbeats 480000 in
theorem error (r : ℕ) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2)
    (hs : (∑ i ∈ S, g i) ≤ 36) :
    extra S g r ≤ fee (r+1) * model S g := by
  rw [fee,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  refine (coefficient r (fun i hi => (hg i hi).1)).trans ?_
  calc
    _ ≤ ∏ i ∈ S, (exp (6*g i) * (1-g i)) :=
      Finset.prod_le_prod₀ (fun i hi => by have h := (hg i hi).1; positivity)
        (fun i hi => single (hg i hi).1 (hg i hi).2)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (Finset.prod_nonneg fun i hi => by have h := (hg i hi).2; linarith)

end RigidTwo.ShortTail
end

/- Upstream section ShortLocal. -/
section
open scoped BigOperators Classical
open Real RigidTwo.ShortBlock RigidTwo.ShortPair RigidTwo.ShortTail RigidTwo.ShortJoin RigidTwo.MasterCrt

namespace RigidTwo.ShortLocal

variable {S : Finset ℕ} {z r : ℕ} {g : ℕ → ℝ}

set_option maxHeartbeats 500000 in
private theorem cap (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z)
    {A : Finset ℕ} (ht : A ⊆ S) (hr : A.card ≤ r) : modulus A ≤ z ^ r := by
  calc
    _ ≤ ∏ _i ∈ A, z := Finset.prod_le_prod' fun i hi => hs i (ht hi)
    _ = z^A.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hz hr

set_option maxHeartbeats 500000 in
def block (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z) (r : ℕ) : Pack S (z^r) z where
  U := terms S r
  B := S.powersetCard (r+1)
  iu := fun _ h => Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  ib := fun _ h => (Finset.mem_powersetCard.mp h).1
  dis := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have h := (Finset.mem_filter.mp hi).2
    have hh := (Finset.mem_powersetCard.mp hj).2
    omega
  lu := fun _ h => cap hz hs (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)
    (Finset.mem_filter.mp h).2
  lb := by
    rw [← pow_succ]
    exact fun _ h => cap hz hs (Finset.mem_powersetCard.mp h).1
      (Finset.mem_powersetCard.mp h).2.le

variable (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z)

set_option maxHeartbeats 500000 in
theorem tail (hr : Even r) (g : ℕ → ℝ) :
    -eval (block hz hs r).B g = extra S g r := by
  have ho : Odd (r+1) := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hr)
  change -(∑ W ∈ S.powersetCard (r+1), ∏ i ∈ W, -g i) = _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hW).2, ho.neg_one_pow,neg_one_mul,neg_neg]

set_option maxHeartbeats 500000 in
theorem sandwich (hr : Even r) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) :
    Sandwich (block hz hs r) g := by
  have hh := ShortBlock.bounds S g r hg hr
  refine ⟨Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hg i hi).2),hh.1,?_⟩
  rw [tail hz hs hr,sub_le_iff_le_add,add_comm]
  exact hh.2

set_option maxHeartbeats 500000 in
theorem error (hr : Even r) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2)
    (hu : (∑ i ∈ S, g i) ≤ 36) :
    Error (block hz hs r) g (fee (r+1)) := by
  unfold Error
  rw [tail hz hs hr]
  have hb := sandwich hz hs hr (fun i hi => ⟨(hg i hi).1,(hg i hi).2.trans (by norm_num)⟩)
  exact (ShortTail.error r hg hu).trans (mul_le_mul_of_nonneg_left hb.hi (by unfold fee; positivity))

end RigidTwo.ShortLocal
end

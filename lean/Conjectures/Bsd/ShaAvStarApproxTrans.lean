import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarMixtureEntry
import Conjectures.Bsd.ShaAvStarErrorSum
import Conjectures.Bsd.ShaAvStarSmallError

open Conjectures.Bsd
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Finset

variable {S X Y Z : Type} [Fintype S] [Fintype Y] [Fintype Z]

omit [Fintype Z] in
private lemma composeMix (k k' r r' : ℕ) (L : Layout S X) (M : Layout S Y) (N : Layout S Z)
    (f : X × Y → ℚ) (g : Y × Z → ℚ)
    (hf : Mixture k r (L.prod M) f) (hg : Mixture k' r' (M.prod N) g) :
    Mixture (k + k') (r + r' + Fintype.card Y) (L.prod N)
      (fun p => ∑ y, f (p.1, y) * g (y, p.2)) := by
  obtain ⟨I, _, a, hi, ha, ea⟩ := hf
  obtain ⟨J, _, b, hj, hb, eb⟩ := hg
  refine ⟨Y × I × J, inferInstance, fun i p => a i.2.1 (p.1,i.1) * b i.2.2 (i.1,p.2), ?_, ?_, ?_⟩
  · rw [Fintype.card_prod,Fintype.card_prod,pow_add,pow_add,mul_comm (Fintype.card Y)]
    exact Nat.mul_le_mul (Nat.mul_le_mul hi hj) Nat.lt_two_pow_self.le
  · rintro ⟨y,i,j⟩
    obtain ⟨u,hu,su,eu⟩ := ha i
    obtain ⟨v,hv,sv,ev⟩ := hb j
    refine ⟨fun s p => u s (p.1,y) * v s (y,p.2), ?_, ?_, ?_⟩
    · intro s p q e
      exact congrArg₂ (· * ·) (hu s _ _ ⟨e.1,M.refl s y⟩) (hv s _ _ ⟨M.refl s y,e.2⟩)
    · exact fun s p => ShaAvStarSmallError.2.2.2.2.1 _ _ _ _ (su s _) (sv s _)
    · intro p
      simp only [eu,ev,finprod_eq_prod_of_fintype,prod_mul_distrib]
  · intro p
    simp only [Fintype.sum_prod_type,ea,eb,sum_mul,mul_sum]
    exact sum_congr rfl (fun y _ => sum_comm)

omit [Fintype S] in
private lemma composeApply (f : X × Y → ℚ) (g : Y × Z → ℚ) (u : Z → ℚ) (x : X) :
    applyK (fun p => ∑ y, f (p.1,y) * g (y,p.2)) u x = applyK f (applyK g u) x := by
  simp only [applyK,finsum_eq_sum_of_fintype,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

private lemma composeApprox {b k k' r r' m q : ℕ}
    (hm : r + k * Fintype.card S ≤ m) (hq : Fintype.card Y ≤ 2 ^ q)
    (L : Layout S X) (t : X → ℚ) (M : Layout S Y) (v : Y → ℚ) (N : Layout S Z) (u : Z → ℚ)
    (h : Approx (b + 1) k r L t M v) (h' : Approx (b + 1 + m + q) k' r' M v N u) :
    Approx b (k + k') (r + r' + Fintype.card Y) L t N u := by
  obtain ⟨f,hf,ht,hb⟩ := ShaAvStarMixtureEntry.2.2.2.2 _ _ _ _ _ _ _ h
  obtain ⟨g,hg,he⟩ := h'
  refine ⟨_, composeMix _ _ _ _ L M N f g hf hg, fun x => ?_⟩
  rw [composeApply, show t x - applyK f (applyK g u) x =
    (t x - applyK f v x) + (applyK f v x - applyK f (applyK g u) x) by ring]
  refine ShaAvStarSmallError.2.2.2.2.2.2.2.2.2.1 b _ _ (ht x) ?_
  refine ShaAvStarErrorSum.2.1 (m := m) hq f v (applyK g u) x ?_ ?_ he
  · intro y
    apply (hb (x,y)).1.trans
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hm
  · intro y
    obtain ⟨a,ha⟩ := (hb (x,y)).2
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show k * Fintype.card S ≤ m by omega)
    refine ⟨a*2^j,?_⟩
    rw [hj,pow_add,pow_mul,← mul_assoc,ha]
    push_cast
    rfl

theorem Conjectures.Bsd.ShaAvStarApproxTrans : (((∀ {S X Y Z : Type} [Fintype S] [Fintype Y] (k k' r r' : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) (f : X × Y → ℚ) (g : Y × Z → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r (L.prod M) f → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k' r' (M.prod N) g → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture (k + k') (r + r' + Fintype.card Y) (L.prod N) (fun p => ∑ y, f (p.1, y) * g (y, p.2))) ∧ (∀ {X Y Z : Type} [Fintype Y] [Fintype Z] (f : X × Y → ℚ) (g : Y × Z → ℚ) (u : Z → ℚ) (x : X), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.applyK (fun p => ∑ y, f (p.1, y) * g (y, p.2)) u x = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.applyK f (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.applyK g u) x) ∧ (∀ {S X Y Z : Type} [Fintype S] [Fintype Y] [Fintype Z] {b' k k' r r' m q : ℕ}, r + k * Fintype.card S ≤ m → Fintype.card Y ≤ 2 ^ q → ∀ (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (v : Y → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) (u : Z → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx (b' + 1) k r L t M v → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx (b' + 1 + m + q) k' r' M v N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b' (k + k') (r + r' + Fintype.card Y) L t N u) ∧ (∀ {S X Y Z : Type} [Fintype S] [Fintype Y] [Fintype Z] (k k' r r' : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (v : Y → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) (u : Z → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx 1 k r L t M v → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx (1 + (r + k * Fintype.card S) + Fintype.card Y) k' r' M v N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx 0 (k + k') (r + r' + Fintype.card Y) L t N u))) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro S X Y Z _ _
    exact composeMix
  · intro X Y Z _ _
    exact composeApply
  · intro S X Y Z _ _ _ b k k' r r' m q
    exact composeApprox
  · intro S X Y Z _ _ _ k k' r r' L t M v N u h h'
    exact composeApprox (b := 0) le_rfl Nat.lt_two_pow_self.le L t M v N u h h'

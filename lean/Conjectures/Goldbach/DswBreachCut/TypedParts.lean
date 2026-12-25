import Conjectures.Goldbach.DswBreachCut.PeelColors
import Conjectures.Goldbach.DswBreachCut.WiderProgression

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Types
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open Zone
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}

variable {u v l E w : ℕ} {Q D : F[X]} {a : F}

open OddTwin.AsymmetricRough
variable {α β : Multiset ℕ} {P U : F[X]}


def shape (P : F[X]) : Multiset ℕ := (normalizedFactors P).map natDegree

def part (Q : F[X]) (ds : Multiset ℕ) : Finset F[X] :=
  (Fourth.den F ds.sum ds).filter fun P => IsCoprime P Q

omit [Fintype F] in
lemma nf_monic (hm : P.Monic) : (normalizedFactors P).prod = P := by
  rw [prod_normalizedFactors_eq hm.ne_zero,hm.normalize_eq_self]

omit [Fintype F] in
lemma sum_shape (hm : P.Monic) : (shape P).sum = P.natDegree := by
  have he : 0 ∉ normalizedFactors P :=
    fun hx => ((mem_factorSet hm.ne_zero).mp (Multiset.mem_toFinset.mpr hx)).2.1.ne_zero rfl
  rw [shape,← natDegree_multiset_prod _ he,nf_monic hm]

lemma mem_part : P ∈ part Q ds ↔ P.Monic ∧ Squarefree P ∧ shape P = ds ∧ IsCoprime P Q := by
  simp only [part,Fourth.den,mem_filter,mem_dswM_iff]
  constructor
  · rintro ⟨⟨⟨h₁,_⟩,h₂,h₃⟩,h₄⟩;exact ⟨h₁,h₂,h₃,h₄⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨⟨⟨h₁,(sum_shape h₁).symm.trans (congrArg Multiset.sum h₃)⟩,h₂,h₃⟩,h₄⟩

lemma part_degree (hp : P ∈ part Q ds) : P ∈ M F ds.sum := by
  obtain ⟨hm,_,he,_⟩ := mem_part.mp hp
  exact ⟨hm,(sum_shape hm).symm.trans (congrArg Multiset.sum he)⟩

lemma part_card (hp : P ∈ part Q ds) : (factorSet P).card = ds.card := by
  obtain ⟨hm,hs,he,_⟩ := mem_part.mp hp
  rw [← he,shape,Multiset.card_map,factorSet,Multiset.toFinset_card_of_nodup
    ((squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs)]

lemma part_product (hp : P ∈ part Q α) (hu : U ∈ part Q β)
    (hd : Disjoint (factorSet P) (factorSet U)) : P*U ∈ part Q (α+β) := by
  obtain ⟨hm,hs,he,hc⟩ := mem_part.mp hp
  obtain ⟨hn,ht,hf,hg⟩ := mem_part.mp hu
  refine mem_part.mpr ⟨hm.mul hn,?_,?_,hc.mul_left hg⟩
  · rw [squarefree_iff_nodup_normalizedFactors (hm.mul hn).ne_zero,
      normalizedFactors_mul hm.ne_zero hn.ne_zero,Multiset.nodup_add]
    refine ⟨(squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs,
      (squarefree_iff_nodup_normalizedFactors hn.ne_zero).mp ht,?_⟩
    rw [Multiset.disjoint_left]
    exact fun h₁ h₂ => Finset.disjoint_left.mp hd
      (Multiset.mem_toFinset.mpr h₁) (Multiset.mem_toFinset.mpr h₂)
  rw [shape,normalizedFactors_mul hm.ne_zero hn.ne_zero,Multiset.map_add]
  exact congrArg₂ (· + ·) he hf

lemma sub_part {s : Multiset F[X]} (hp : P ∈ part Q ds)
    (hs : s ≤ normalizedFactors P) :
    s.prod ∈ part Q (s.map natDegree) ∧ normalizedFactors s.prod = s := by
  obtain ⟨hm,ht,_,hc⟩ := mem_part.mp hp
  have h₁ (x : F[X]) (hx : x ∈ s) : Irreducible x ∧ x.Monic ∧ x ∣ P :=
    (mem_factorSet hm.ne_zero).mp (Multiset.mem_toFinset.mpr (Multiset.mem_of_le hs hx))
  have h₂ : s.prod.Monic := by
    simpa using monic_multiset_prod_of_monic s id (fun x hx => (h₁ x hx).2.1)
  have h₃ : normalizedFactors s.prod = s := by
    rw [normalizedFactors_prod_eq s (fun x hx => (h₁ x hx).1)]
    exact Multiset.map_congr rfl (fun x hx => (h₁ x hx).2.1.normalize_eq_self) |>.trans
      (Multiset.map_id _)
  refine ⟨mem_part.mpr ⟨h₂,?_,by rw [shape,h₃],?_⟩,h₃⟩
  · rw [squarefree_iff_nodup_normalizedFactors h₂.ne_zero,h₃]
    exact Multiset.nodup_of_le hs ((squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp ht)
  exact hc.of_isCoprime_of_dvd_left
    ((dvd_iff_normalizedFactors_le_normalizedFactors h₂.ne_zero hm.ne_zero).mpr (h₃.symm ▸ hs))

lemma part_sealed {j : ℕ} (hp : P ∈ part Q ds) (hd : ∀ d ∈ ds, j ≤ d)
    (hQ : h ∣ Q) : Overlap.sealedAt j h P := by
  obtain ⟨hm,_,he,hc⟩ := mem_part.mp hp
  refine ⟨hc.of_isCoprime_of_dvd_right hQ,?_⟩
  intro G hG hg
  obtain ⟨hmG,hgp⟩ := (mem_monicDivisors_iff hm.ne_zero).mp hG
  have hn : normalizedFactors G ≠ 0 := fun e => hg (by rw [← nf_monic hmG,e,Multiset.prod_zero])
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hn
  have hl := (dvd_iff_normalizedFactors_le_normalizedFactors hmG.ne_zero hm.ne_zero).mp hgp
  apply le_trans _ (natDegree_le_of_dvd
    ((mem_factorSet hmG.ne_zero).mp (Multiset.mem_toFinset.mpr hx)).2.2 hmG.ne_zero)
  exact hd _ (by rw [← he];exact Multiset.mem_map.mpr ⟨x,Multiset.mem_of_le hl hx,rfl⟩)

end DswBreach.Types

import Mathlib
import Conjectures.EdgePublic.HcCocharacterFiltrationsApartmentFixed.Span
import Conjectures.EdgePublic.HcCocharacterFiltrationsApartmentFixed.Extract
import Conjectures.EdgePublic.HcCocharacterFiltrationsApartmentFixed.Transport

universe v
set_option maxHeartbeats 400000 in
theorem HCF.second (first : (by
  classical
  exact (∀ (F : Type v) [NontriviallyNormedField F] (n : ℕ),
 let M := Matrix (Fin n) (Fin n) F
 let co := fun (A : Mˣ) (w : Fin n → ℤ) (s : F) =>
   (A : M) * Matrix.diagonal (fun i => s ^ w i) * (↑A⁻¹ : M)
 let fil := fun (A : Mˣ) (w : Fin n → ℤ) (k : ℤ) =>
   Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧ x = fun j => (A : M) j i}
 ∀ (G : Subgroup Mˣ), IsClosed (G : Set Mˣ) →
 ∀ (A B : Mˣ) (w z : Fin n → ℤ),
 (∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : M) = co A w s) →
 (∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : M) = co B z s) →
 (∀ g ∈ G,
   (∀ k x, x ∈ fil A w k → (g : M).mulVec x ∈ fil A w k) ↔
   ∃ h ∈ G, Filter.Tendsto (fun s : F => co A w s * (g : M) * co A w s⁻¹)
     (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (h : M))) ∧
 ((∀ k, fil A w k = fil B z k) →
   ∃ h ∈ G,
     Filter.Tendsto (fun s : F => co A w s * co B z s⁻¹)
       (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (h : M)) ∧
     Filter.Tendsto (fun s : F => co A w s * (h : M) * co A w s⁻¹)
       (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (1 : M)) ∧
     ∀ s : F, (h : M) * co B z s * (↑h⁻¹ : M) = co A w s)))) : (by
  classical
  exact (let U := Type v
 ∀ (F : U) [NontriviallyNormedField F] [IsUltrametricDist F]
 (r n : ℕ) (χ : Fin n → Fin r → ℤ),
 (∀ (A : U) [CommRing A] [Algebra F A],
   Function.Injective (fun t : Fin r → Aˣ => fun i : Fin n => ∏ j, (t j) ^ (χ i j))) →
 Submodule.span ℤ (Set.range χ) = ⊤ ∧
 ∀ (π : F), 0 < ‖π‖ → ‖π‖ < 1 →
 let M := Matrix (Fin n) (Fin n) F
 let co := fun (A : Mˣ) (w : Fin n → ℤ) (s : F) =>
   (A : M) * Matrix.diagonal (fun i => s ^ w i) * (↑A⁻¹ : M)
 let fil := fun (A : Mˣ) (w : Fin n → ℤ) (k : ℤ) =>
   Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧ x = fun j => (A : M) j i}
 ∀ (A : Mˣ) (w : Fin n → ℤ) (K R : Set Mˣ), IsCompact K → IsCompact R →
 ∀ (left right : ℕ → Mˣ) (lam : ℕ → Fin r → ℤ),
 (∀ k, 0 < k → left k ∈ K ∧ right k ∈ R ∧
   co A w (π ^ (-(k : ℤ))) = (left k : M) *
     Matrix.diagonal (fun i => π ^ (∑ j, χ i j * lam k j)) * (right k : M)) →
 (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 0 < k → ∀ j,
   |(lam k j : ℝ) / (k : ℝ)| ≤ C) ∧
 ∀ τ : ℕ → ℕ, StrictMono τ →
 ∃ (d : Fin r → ℤ) (σ : ℕ → ℕ) (i : Mˣ) (e : Equiv.Perm (Fin n)),
 StrictMono σ ∧ Set.range σ ⊆ Set.range τ ∧ (∀ k, 0 < σ k) ∧ i ∈ K ∧
 Filter.Tendsto (fun k => left (σ k)) Filter.atTop (nhds i) ∧
 Filter.Tendsto (fun k => fun j => (lam (σ k) j : ℝ) / (σ k : ℝ))
   Filter.atTop (nhds (fun j => -(d j : ℝ))) ∧
 (∀ u, ∑ j, χ u j * d j = w (e u)) ∧
 (∀ k, fil i (fun u => ∑ j, χ u j * d j) k = fil A w k) ∧
 (∀ G : Subgroup Mˣ, IsClosed (G : Set Mˣ) → K ⊆ (G : Set Mˣ) →
   (∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : M) = co A w s) →
   (∀ (z : Fin r → ℤ) (s : F), s ≠ 0 →
     ∃ g ∈ G, (g : M) = Matrix.diagonal (fun u => s ^ (∑ j, χ u j*z j))) →
   ∃ g ∈ G, ∀ s : F, co A w s = (g : M) *
     Matrix.diagonal (fun u => s ^ (∑ j, χ u j*d j)) * (↑g⁻¹ : M)) ∧
 ∀ (B : Type*) (act : Mˣ → B → B) (p : (Fin r → ℝ) → B) (C : Set B),
 (∀ g ∈ K, ∀ Y ∈ C, act g Y = Y) →
 ∀ Y ∈ C, (∃ y, p y = Y) → Y ∈ Set.range (fun y => act i (p y)))) := by
  classical
  intro U F _ _ r n χ hinj
  have hspan := HCF.span_top F r n χ hinj
  refine ⟨hspan, ?_⟩
  intro π hp hp1 M co fil A w K R hK hR left right lam eq
  obtain ⟨hb, hsub⟩ :=
    HCF.extract F r n χ hspan π hp hp1 A w K R hK hR left right lam eq
  refine ⟨hb, ?_⟩
  intro τ ht
  obtain ⟨d,σ,i,e,hs,hst,hpos,hi,hleft,hd,he⟩ := hsub τ ht
  have hfil : ∀ k, fil i (fun u => ∑ j, χ u j * d j) k = fil A w k :=
    HCF.fil_eq F r n χ π hp hp1 A w R hR left right lam σ hs i hleft
      (fun k => (eq _ (hpos k)).2) d hd e he
  refine ⟨d,σ,i,e,hs,hst,hpos,hi,hleft,hd,he,hfil,?_,?_⟩
  · intro G hG hKG hA hT
    have hiG : i ∈ G := hKG hi
    let v := fun u => ∑ j, χ u j * d j
    have hB : ∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : M) = co i v s := by
      intro s hne
      obtain ⟨g,hg,hval⟩ := hT d s hne
      refine ⟨i*g*i⁻¹, G.mul_mem (G.mul_mem hiG hg) (G.inv_mem hiG), ?_⟩
      change (i : M) * (g : M) * (↑i⁻¹ : M) = _
      simp only [co, v, hval]
    obtain ⟨h,hh,_,_,hc⟩ :=
      (first F n G hG A i w v hA hB).2 (fun k => (hfil k).symm)
    refine ⟨h*i, G.mul_mem hh hiG, fun s => ?_⟩
    refine (hc s).symm.trans ?_
    simp only [v, mul_inv_rev, Units.val_mul, mul_assoc]
  · intro B act p C hf Y hY hy
    obtain ⟨y, rfl⟩ := hy
    exact ⟨y, hf i hi _ hY⟩

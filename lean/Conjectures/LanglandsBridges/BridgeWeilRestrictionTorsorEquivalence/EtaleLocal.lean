import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.EtalePatch

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace WRT

variable {X Y T W : Scheme.{0}} {n : ℕ} {P : Ps Y}

theorem joint (h : Local (J Y) P) (v : Fin n → (T ⟶ Y)) :
    ∃ S : Sieve T, S ∈ Scheme.fpqcTopology T ∧ ∀ (W : Scheme.{0}) (f : W ⟶ T),
      S f → ∀ i, Nonempty (P.obj (op (Over.mk (f ≫ v i)))) := by
  classical
  have aux (s : Finset (Fin n)) : ∃ S : Sieve T, S ∈ Scheme.fpqcTopology T ∧
      ∀ (W : Scheme.{0}) (f : W ⟶ T), S f → ∀ i ∈ s,
        Nonempty (P.obj (op (Over.mk (f ≫ v i)))) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, Scheme.fpqcTopology.top_mem T, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨S,hS,hv⟩ := ih
      obtain ⟨R,hR,hr⟩ := h (Over.mk (v i))
      refine ⟨S ⊓ Sieve.overEquiv _ R, Scheme.fpqcTopology.intersection_covering hS hR,
        fun Z f hf j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hr _ _ ((Sieve.overEquiv_iff R f).mp hf.2)
      · exact hv Z f hf.1 j hj
  obtain ⟨S,hS,hs⟩ := aux Finset.univ
  exact ⟨S,hS,fun W f hf i => hs W f hf i (Finset.mem_univ _)⟩

set_option maxHeartbeats 400000 in
theorem splitLocal (u : Y ⟶ X) (g : T ⟶ X)
    (p : copies T n ⟶ T) (q : copies T n ⟶ Y) (hpb : IsPullback p q g u)
    (hp : ∀ i : Fin n, ins T i ≫ p = 𝟙 _)
    (hP : Presheaf.IsSheaf (J Y) P) (h : Local (J Y) P) :
    ∃ S : Sieve T, S ∈ Scheme.fpqcTopology T ∧ ∀ (W : Scheme.{0}) (f : W ⟶ T),
      S f → Nonempty ((F u ⋙ P).obj (op (Over.mk (f ≫ g)))) := by
  obtain ⟨S, hS, hs⟩ := joint h (fun i => ins T i ≫ q)
  refine ⟨S, hS, fun W f hf => ?_⟩
  let A : Over Y := Over.mk (pullback.snd (f ≫ g) u)
  let a : A.left ⟶ W := pullback.fst (f ≫ g) u
  have he : (a ≫ f) ≫ g = A.hom ≫ u := by rw [Category.assoc]; exact pullback.condition
  let φ := hpb.lift _ _ he
  refine patch hP A φ a (fun i => f ≫ ins T i ≫ q) (hs W f hf) ?_
  intro Z b i c hc
  have h₁ := congrArg (fun d => d ≫ p) hc
  have h₂ := congrArg (fun d => d ≫ q) hc
  rw [Category.assoc, Category.assoc, hp, Category.comp_id, hpb.lift_fst] at h₁
  rw [Category.assoc, Category.assoc, hpb.lift_snd] at h₂
  rw [h₂, ← h₁]
  simp only [Category.assoc]

theorem localOfCover (H : Ps X) (g : T ⟶ X) (a : W ⟶ T)
    (ha : Sieve.generate (Presieve.singleton a) ∈ Scheme.fpqcTopology T)
    (h : ∃ S : Sieve W, S ∈ Scheme.fpqcTopology W ∧ ∀ (Z : Scheme.{0}) (f : Z ⟶ W),
      S f → Nonempty (H.obj (op (Over.mk (f ≫ a ≫ g))))) :
    ∃ S : Sieve (Over.mk g), S ∈ J X (Over.mk g) ∧ ∀ (V : Over X) (f : V ⟶ Over.mk g),
      S f → Nonempty (H.obj (op V)) := by
  obtain ⟨S, hS, hs⟩ := h
  let R : Sieve (Over.mk g) :=
    { arrows V _ := Nonempty (H.obj (op V))
      downward_closed := fun h f => h.map (H.map f.op) }
  refine ⟨R, ?_, fun _ _ h => h⟩
  rw [GrothendieckTopology.mem_over_iff]
  apply Scheme.fpqcTopology.transitive ha
  rintro V b ⟨_, d, _, h', rfl⟩
  cases h'
  rw [Sieve.pullback_comp]
  apply Scheme.fpqcTopology.pullback_stable
  refine Scheme.fpqcTopology.superset_covering ?_ hS
  intro Z f hf
  change Sieve.overEquiv _ R (f ≫ a)
  rw [Sieve.overEquiv_iff]
  change Nonempty (H.obj (op (Over.mk ((f ≫ a) ≫ g))))
  rw [Category.assoc]
  exact hs Z f hf

end WRT

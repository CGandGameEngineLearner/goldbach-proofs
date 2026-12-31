import Mathlib
import Conjectures.LanglandsBridges.BridgeLegOperatorsToAllPlaces.Packet

namespace Leg1229
variable {k Γ H V : Type} [Field k] [Group Γ] [Group H] [AddCommGroup V] [Module k V]
    (I : ∀ m, Subalgebra k ((Fin m → H) → k))
    (op : ∀ m, (Fin m → Γ) → (I m) → Module.End k V)

theorem words
    (hs : ∀ {m l : ℕ} (w : Fin l → List (Fin m)) (f : I l),
      (fun x : Fin m → H => f.val (fun j => ((w j).map x).prod)) ∈ I m)
    (hp : ∀ m l (s : Fin l → Option (Fin m)) (f : I l) (u : I m),
      (∀ x : Fin m → H, u.val x = f.val (fun i => (s i).elim 1 x)) →
      ∀ y : Fin m → Γ, op m y u = op l (fun i => (s i).elim 1 y) f)
    (hc : ∀ m (i j : Fin m) (f : I (m+1)) (u : I m),
      (∀ x : Fin m → H, u.val x = f.val (Fin.cons (α := fun _ => H) (x i * x j) x)) →
      ∀ y : Fin m → Γ, op m y u = op (m+1) (Fin.cons (α := fun _ => Γ) (y i * y j) y) f) :
    ∀ m (y : Fin m → Γ) l (w : Fin l → List (Fin m)) (f : I l) (u : I m),
      (∀ x : Fin m → H, u.val x = f.val (fun j => ((w j).map x).prod)) →
      op m y u = op l (fun j => ((w j).map y).prod) f := by
  classical
  intro m y l w f u hu
  generalize hN : (∑ j, (w j).length) = N
  induction N using Nat.strong_induction_on generalizing m with
  | ind N ih =>
    by_cases h : ∀ j, (w j).length ≤ 1
    · let s := fun j => (w j).head?
      have short {G : Type} [Group G] (x : Fin m → G) :
          (fun j => ((w j).map x).prod) = fun j => (s j).elim 1 x := by
        funext j
        have hh := h j
        dsimp only [s]
        cases ew : w j with
        | nil => rfl
        | cons a t =>
          cases t with
          | nil => simp
          | cons b t => simp [ew] at hh
      rw [short]
      exact hp m l s f u (fun x => by rw [hu,short]) y
    push Not at h
    obtain ⟨t,ht⟩ := h
    obtain ⟨a,b,v,he⟩ : ∃ a b v, w t = a :: b :: v := by
      cases e : w t with
      | nil => simp [e] at ht
      | cons a v =>
        cases v with
        | nil => simp [e] at ht
        | cons b v => exact ⟨_,_,_,rfl⟩
    let w' : Fin l → List (Fin (m+1)) :=
      fun j => if j = t then 0 :: v.map Fin.succ else (w j).map Fin.succ
    have hN' : (∑ j, (w' j).length) < N := by
      rw [← hN]
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = t
        · simp [w',hj,he]
        · simp [w',hj]
      exact ⟨t, Finset.mem_univ _, by simp [w',he]⟩
    have restore {G : Type} [Group G] (x : Fin m → G) :
        (fun j => ((w' j).map (Fin.cons (α := fun _ => G) (x a*x b) x)).prod) =
          fun j => ((w j).map x).prod := by
      funext j
      by_cases hj : j = t
      · simp [w',hj,he,List.map_map,Function.comp_def,mul_assoc]
      · simp [w',hj,List.map_map,Function.comp_def]
    let g : I (m+1) := ⟨_,hs w' f⟩
    rw [hc m a b g u _ y, ih _ hN' _ _ w' g (fun _ => rfl) rfl,restore]
    intro x
    rw [hu,← restore]

end Leg1229
namespace Leg1229
theorem linear {k Γ H V J : Type} [Field k] [Group Γ] [Group H] [AddCommGroup V] [Module k V]
    (I : ∀ m, Subalgebra k ((Fin m → H) → k)) (T : J → Module.End k V) :
    ∀ (U W : ℕ → Type) [∀ m, AddCommGroup (U m)] [∀ m, Module k (U m)]
      [∀ m, AddCommGroup (W m)] [∀ m, Module k (W m)]
      (c : ∀ m, V →ₗ[k] U m) (sp : ∀ m, U m ≃ₗ[k] W m)
      (ρ : ∀ m, Representation k (Fin m → Γ) (W m))
      (b : ∀ m, I m →ₗ[k] U m →ₗ[k] V) (T' : ∀ m, J → Module.End k (W m)),
    (∀ m i v, T' m i (sp m (c m v)) = sp m (c m (T i v))) →
    (∀ m i f w, T i (b m f ((sp m).symm w)) = b m f ((sp m).symm (T' m i w))) →
    (∀ m i y, Commute (T' m i) (ρ m y)) →
    let op := fun m (y : Fin m → Γ) (f : I m) =>
      (b m f).comp ((sp m).symm.toLinearMap.comp ((ρ m y).comp ((sp m).toLinearMap.comp (c m))))
    (∀ m y f g, op m y (f+g) = op m y f + op m y g) ∧
    (∀ m y (a : k) f, op m y (a • f) = a • op m y f) ∧
    (∀ m y f i, Commute (op m y f) (T i)) := by
  intro U W _ _ _ _ c sp ρ b Ts h1 h2 h3 op
  refine ⟨?_,?_,?_⟩
  · intro m y f g
    ext v
    simp only [op,map_add,LinearMap.comp_apply,LinearMap.add_apply]
  · intro m y a f
    ext v
    simp only [op,map_smul,LinearMap.comp_apply,LinearMap.smul_apply]
  intro m y f i
  apply LinearMap.ext
  intro v
  change b m f ((sp m).symm (ρ m y (sp m (c m (T i v))))) =
    T i (b m f ((sp m).symm (ρ m y (sp m (c m v)))))
  rw [h2,← h1]
  exact congrArg (fun z => b m f ((sp m).symm z))
    (LinearMap.congr_fun (h3 m i y).eq (sp m (c m v))).symm

end Leg1229
namespace Leg1229
variable {k Γ H V : Type} [Field k] [Group Γ] [Group H] [AddCommGroup V] [Module k V]
    (I : ∀ m, Subalgebra k ((Fin m → H) → k))
    (op : ∀ m, (Fin m → Γ) → (I m) → Module.End k V)

theorem mult
    (hs : ∀ {m l : ℕ} (w : Fin l → List (Fin m)) (f : I l),
      (fun x : Fin m → H => f.val (fun j => ((w j).map x).prod)) ∈ I m)
    (hp : ∀ m l (s : Fin l → Option (Fin m)) (f : I l) (u : I m),
      (∀ x : Fin m → H, u.val x = f.val (fun i => (s i).elim 1 x)) →
      ∀ y : Fin m → Γ, op m y u = op l (fun i => (s i).elim 1 y) f)
    (h1 : op 0 1 1 = 1)
    (hm : ∀ m l (f : I m) (g : I l) (u : I (m+l)),
      (∀ (x : Fin m → H) (z : Fin l → H), u.val (Fin.append x z) = f.val x * g.val z) →
      ∀ (y : Fin m → Γ) (w : Fin l → Γ),
        op (m+l) (Fin.append y w) u = op m y f * op l w g) :
    (∀ m y, op m y 1 = 1) ∧
    (∀ m y f g, op m y (f*g) = op m y f * op m y g) ∧
    (∀ m y f l w g, Commute (op m y f) (op l w g)) := by
  let pull {d a : ℕ} (s : Fin a → Fin d) (f : I a) : I d :=
    ⟨_,hs (fun i => [s i]) f⟩
  have val {d a : ℕ} (s : Fin a → Fin d) (f : I a) (x : Fin d → H) :
      (pull s f).val x = f.val (fun i => x (s i)) := by
    change f.val (fun i => ([s i].map x).prod) = _
    simp
  have prod {d m l : ℕ} (s : Fin m → Fin d) (t : Fin l → Fin d)
      (f : I m) (g : I l) (y : Fin d → Γ) :
      op d y (pull s f * pull t g) =
        op m (fun i => y (s i)) f * op l (fun i => y (t i)) g := by
    let a : Fin m → Fin (m+l) := Fin.castAdd l
    let b : Fin l → Fin (m+l) := Fin.natAdd m
    let u := pull a f * pull b g
    have e := hm m l f g u (by
      intro x z
      change (pull a f).val _ * (pull b g).val _ = _
      simp only [val,a,b,Fin.append_left,Fin.append_right])
    let h : Fin (m+l) → Option (Fin d) := fun i => some (Fin.append s t i)
    have eq := hp d (m+l) h u (pull s f * pull t g) (by
      intro x
      change (pull s f).val x * (pull t g).val x = (pull a f).val _ * (pull b g).val _
      simp only [val,a,b,h,Option.elim_some,Fin.append_left,Fin.append_right]) y
    have hh : (fun i => (h i).elim 1 y) =
        Fin.append (fun i => y (s i)) (fun i => y (t i)) := by
      funext i
      refine Fin.addCases (m := m) (n := l) ?_ ?_ i
      · intro j
        simp [h]
      · intro j
        simp [h]
    rw [eq,hh,e]
  refine ⟨?_,?_,?_⟩
  · intro m y
    have h := hp m 0 (fun _ => none) 1 1 (fun _ => rfl) y
    rw [h]
    exact h1
  · intro m y f g
    have h (u : I m) : pull id u = u := Subtype.ext (funext (val id u))
    simpa only [h,id_eq] using prod id id f g y
  · intro m y f l w g
    let a : Fin m → Fin (m+l) := Fin.castAdd l
    let b : Fin l → Fin (m+l) := Fin.natAdd m
    have hf := prod a b f g (Fin.append y w)
    have hg := prod b a g f (Fin.append y w)
    rw [mul_comm] at hg
    change op m y f * op l w g = op l w g * op m y f
    simpa only [a,b,Fin.append_left,Fin.append_right] using hf.symm.trans hg

end Leg1229
namespace Leg1229

theorem algebra {k Γ H V J : Type} [Field k] [Group Γ] [Group H] [AddCommGroup V] [Module k V]
    (I : ∀ m, Subalgebra k ((Fin m → H) → k))
    (op : ∀ m, (Fin m → Γ) → (I m) → Module.End k V)
    (T : J → Module.End k V)
    (ha : ∀ m y f g, op m y (f+g) = op m y f + op m y g)
    (hs : ∀ m y (a : k) f, op m y (a • f) = a • op m y f)
    (ht : ∀ m y f i, Commute (op m y f) (T i))
    (ho : ∀ m y, op m y 1 = 1)
    (hm : ∀ m y f g, op m y (f*g) = op m y f * op m y g)
    (hc : ∀ m y f l w g, Commute (op m y f) (op l w g)) :
    ∃ (R : Subalgebra k (Module.End k V)) (D : ∀ m, (Fin m → Γ) → I m →ₐ[k] R),
      IsMulCommutative R ∧ (∀ r : R, ∀ i, Commute (R.val r) (T i)) ∧
      ∀ m y f, R.val (D m y f) = op m y f := by
  let S := {a : Module.End k V | ∃ m y f, a = op m y f}
  let R := Algebra.adjoin k S
  have h (m : ℕ) (y : Fin m → Γ) (f : I m) : op m y f ∈ R :=
    Algebra.subset_adjoin ⟨m,y,f,rfl⟩
  let F (m : ℕ) (y : Fin m → Γ) : I m →ₗ[k] R :=
    ⟨⟨fun f => ⟨op m y f,h m y f⟩,fun a b => Subtype.ext (ha m y a b)⟩,
     fun c f => Subtype.ext (hs m y c f)⟩
  let D (m : ℕ) (y : Fin m → Γ) : I m →ₐ[k] R := AlgHom.ofLinearMap (F m y)
    (Subtype.ext (ho m y)) (fun a b => Subtype.ext (hm m y a b))
  refine ⟨R,D,Algebra.isMulCommutative_adjoin k ?_,?_,fun _ _ _ => rfl⟩
  · rintro _ ⟨m,y,f,rfl⟩ _ ⟨l,w,g,rfl⟩ _
    exact hc m y f l w g
  intro r i
  apply Commute.symm
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute r.property
  rintro _ ⟨m,y,f,rfl⟩
  exact (ht m y f i).symm

end Leg1229

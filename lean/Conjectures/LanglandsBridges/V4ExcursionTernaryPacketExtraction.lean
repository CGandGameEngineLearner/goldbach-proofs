import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Words
import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Empty
import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Props
import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Field

set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction : (by
  classical
  exact
    ∀ (Γ P : Type) [Group Γ] [TopologicalSpace Γ] (W : Subgroup Γ) (geom : Set Γ)
      (l n d : ℕ) [Fact l.Prime] (k : Type) [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k],
    let I := Fin n
    let M := Matrix I I k
    let A := Matrix (Fin d) (Fin d) k
    let Z := Bool × I × I
    let coord := fun (a : Mˣ) (i : Z) =>
      if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
    ∀ (L : Subgroup Mˣ) (τ : Γ →* Equiv.Perm I) (δ : Γ →* MulAut L)
      (inertia fr : P → Set Γ) (t : P → L),
    let perm := fun g : Γ => (Matrix.of fun i j => if i = τ g j then 1 else 0 : M)
    let X := fun m : ℕ => Fin m → L
    let Y := fun m : ℕ => Fin m → Γ
    let pol := fun (m : ℕ) (f : X m → k) =>
      ∃ p : MvPolynomial (Fin m × Z) k, ∀ x : X m,
        f x = MvPolynomial.eval (fun a => coord (x a.1).val a.2) p
    let reg := fun (m : ℕ) (y : Y m) (f : X m → k) =>
      pol m f ∧ ∀ (a : L) (x b : X m),
        (∀ i, (b i).val.val = a.val.val * (x i).val.val *
          Matrix.of (fun s r => a.val.inv (τ (y i)⁻¹ s) (τ (y i)⁻¹ r))) → f b = f x
    let bi := fun (m : ℕ) (y : Y m) (f : X m → k) =>
      pol m f ∧ ∀ (a b : L) (x : X m), f (fun i => a * x i * δ (y i) b) = f x
    let small := fun (m : ℕ) (y : Y m) => m ≤ n^2 + 2 ∧ ∀ i, y i ∈ W
    let ok := fun (m : ℕ) (y : Y m) => m ≤ 2*(n^2 + 3) ∧ ∀ i, y i ∈ W
    ∀ S : ∀ m : ℕ, Y m → (X m → k) → A,
    let single := fun (m : ℕ) (y : Y m) (f : X m → k) =>
      S (m+1) (Fin.cons (α := fun _ : Fin (m+1) => Γ) 1 y)
        (fun x => f (fun i => x i.succ * δ (y i) (x 0)⁻¹))
    let one := fun (g : Γ) (f : X 1 → k) => single 1 (fun _ => g) f
    let traceOp := fun g : Γ => one g (fun x => Matrix.trace ((x 0).val.val * perm g))
    0 < n → 0 < d → geom ⊆ (W : Set Γ) →
    (∀ g (a : L) i j, (δ g a).val.val i j = a.val.val (τ g⁻¹ i) (τ g⁻¹ j)) →
    (∀ v, inertia v ⊆ (W : Set Γ) ∧ fr v ⊆ (W : Set Γ)) →
    (∀ m y, ok m y → ∀ c : k, S m y (fun _ => c) = c • (1 : A)) →
    (∀ m y, ok m y → ∀ f h, bi m y f → bi m y h →
      S m y (f+h) = S m y f + S m y h) →
    (∀ m y, ok m y → ∀ (r : ℕ) (s : Fin r → Fin m), ok r (y ∘ s) →
      ∀ f, bi r (y ∘ s) f → S m y (fun x => f (x ∘ s)) = S r (y ∘ s) f) →
    (∀ m y, ok m y → ∀ (r u : ℕ) (s : Fin r → Fin m) (q : Fin u → Fin m),
      Function.Injective s → Function.Injective q → (∀ i j, s i ≠ q j) →
      ∀ f h, bi r (y ∘ s) f → bi u (y ∘ q) h →
        S m y (fun x => f (x ∘ s) * h (x ∘ q)) = S r (y ∘ s) f * S u (y ∘ q) h) →
    (∀ m y, ok m y → ∀ (r : ℕ) (a b c : Fin r → Fin m),
      let z := fun i => y (a i) * (y (b i))⁻¹ * y (c i)
      ok r z → ∀ f, bi r z f →
        S m y (fun x => f (fun i => x (a i) * δ (y (a i) * (y (b i))⁻¹)
          ((x (b i))⁻¹ * x (c i)))) = S r z f) →
    (∃ B : Subalgebra (Padic l) k, FiniteDimensional (Padic l) B ∧
      ∀ g ∈ W, ∀ i j, traceOp g i j ∈ B) →
    (∀ a ∈ W, ∀ i j, ContinuousOn (fun x => traceOp (x*a) i j) geom) →
    (∀ v, ∀ g ∈ inertia v, ∀ a ∈ W, traceOp (g*a) = traceOp a) →
    (∀ (m : ℕ) (v : Fin m → P) (g : Fin m → Γ) (f : Fin m → X 1 → k)
        (c : Fin m → k), (∀ i, g i ∈ fr (v i) ∧ reg 1 (fun _ => g i) (f i)) →
      Matrix.det (∑ i, c i • (one (g i) (f i) - f i (fun _ => t (v i)) • (1 : A))) = 0) →
    ∃ (x : Fin d → k) (tr : Γ → k) (B : Subalgebra (Padic l) k)
      (E : ∀ m : ℕ, Y m → (X m → k) → k),
      x ≠ 0 ∧ (∀ m y, small m y → ∀ f, reg m y f →
        (single m y f).mulVec x = E m y f • x) ∧
      FiniteDimensional (Padic l) B ∧ (∀ g ∈ W, tr g ∈ B) ∧
      (∀ a ∈ W, ContinuousOn (fun h => tr (h*a)) geom) ∧
      (∀ v, ∀ g ∈ inertia v, ∀ a ∈ W, tr (g*a) = tr a) ∧
      (∀ m y, small m y → ∀ c : k, E m y (fun _ => c) = c) ∧
      (∀ m y, small m y → ∀ f h, reg m y f → reg m y h →
        E m y (f+h) = E m y f + E m y h ∧ E m y (f*h) = E m y f * E m y h) ∧
      (∀ m y, small m y → ∀ r : ℕ, r ≤ n^2 + 2 →
        ∀ (s : Fin r → Fin m) (f : X r → k), reg r (y ∘ s) f →
          E m y (fun u => f (u ∘ s)) = E r (y ∘ s) f) ∧
      (∀ m y, small m y → ∀ w : List (Fin m), w.length ≤ n^2 + 2 →
        E m y (fun u => Matrix.trace ((w.map (fun i => (u i).val.val * perm (y i))).prod)) =
          tr ((w.map y).prod)) ∧
      (∀ v, ∀ g ∈ fr v, ∀ f, reg 1 (fun _ => g) f →
        E 1 (fun _ => g) f = f (fun _ => t v))) := by
  classical
  intro Γ P _ _ W geom l n d _ k _ _ _ _ I M A Z coord L τ δ inertia fr t
    perm X Y pol reg bi small ok S single one traceOp hn hd hgeom hact hw
    hconst hplus hrem hdis htern hB hcont hin hsing
  have H : ETP.Rules W τ δ S := ⟨hact,hconst,hplus,hrem,hdis,htern⟩
  obtain ⟨x,i,hi,he,hf⟩ := ETP.extract fr t hd (fun v => (hw v).2) (ETP.commPack H) hsing
  let E := fun (m : ℕ) (y : Y m) (f : X m → k) => ETP.valAt x i (single m y f)
  let tr := fun g => ETP.valAt x i (traceOp g)
  obtain ⟨B,hfin,helem⟩ := hB
  obtain ⟨B',hfin',helem'⟩ := ETP.extend l d k B x i
  refine ⟨x,tr,B',E,fun h => hi (congrFun h i),he,hfin',fun g hg => helem' _ (helem g hg),
    ?_,fun v g hg a ha => congrArg (ETP.valAt x i) (hin v g hg a ha), ?_, ?_, ?_, ?_, hf⟩
  · intro a ha
    change ContinuousOn (fun y => (∑ j, traceOp (y*a) i j * x j) / x i) geom
    apply ContinuousOn.div_const
    exact continuousOn_finsetSum _ (fun j _ => (hcont a ha i j).mul continuousOn_const)
  · intro m y hy c
    exact ETP.scalar H x i hi hy c
  · intro m y hy f g h₁ h₂
    exact ETP.ringL H x i hi hy f g h₁ h₂ (he m y hy f h₁) (he m y hy g h₂)
  · intro m y hy r hr s f hreg
    exact congrArg (ETP.valAt x i) (ETP.reindex H s (ETP.ceiling (ETP.large hy))
      (ETP.valid (fun j => hy.2 (s j)) (by omega)) hreg)
  · intro m y hy w hw'
    change ETP.valAt x i (ETP.single δ S y (ETP.word τ y w)) = ETP.valAt x i (ETP.trOp τ δ S (w.map y).prod)
    apply congrArg (ETP.valAt x i)
    cases w with
    | nil => exact ETP.emptyWord H (ETP.ceiling (ETP.large hy))
    | cons j w =>
      rw [List.length_cons] at hw'
      exact ETP.words H w.length y j w hy.2 le_rfl (by have := hy.1; omega)

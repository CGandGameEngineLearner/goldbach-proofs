import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge
import Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo
import Conjectures.ListEdgeColouring.KasteleynEllinghamGoddynPlanarRegular

/- The complete-order reduction is reused from @sibuxiang666,
commit dca1c5880672ebccd5cfb5b5f0c7f39f5ddc3a59 (CI job_a1a668f156d581438cc8b726).
Small indices are handled by @nuittk, commit 363c493258db985723f0bf83ff2fc6d30b87cba7
(CI job_56faaecba5eff4c2064414e8). The regular planar case uses @carl-joseph-lee,
commit 09c8d002ea081b4bc12683b009b701d6cf070980 (CI job_fdf5b6f9f50f3c2a572644c2).
Only active vertices have degree equal to the regularity parameter; the
rotation and face maps are reindexed there, with arbitrary values elsewhere. -/

theorem Conjectures.ListEdgeColouring.WaveEightGlobalFamilyAssembly :
(by
  classical
  let AllL (Q : ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), Prop) : Prop :=
    ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) → Q V E ends
  let Adj {V E : Type} (ends : E → Sym2 V) (e f : E) : Prop :=
    e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
  let Proper {V E : Type} (ends : E → Sym2 V) (S : Finset E) (c : E → ℕ) : Prop :=
    ∀ e ∈ S, ∀ f ∈ S, Adj ends e f → c e ≠ c f
  let Sol {V E : Type} (ends : E → Sym2 V) (S : Finset E) (L : E → Finset ℕ) : Prop :=
    ∃ c, Proper ends S c ∧ ∀ e ∈ S, c e ∈ L e
  let Plain {V E : Type} (ends : E → Sym2 V) (S : Finset E) (k : ℕ) : Prop :=
    ∃ c, Proper ends S c ∧ (S.image c).card ≤ k
  let Exact {E : Type} (S : Finset E) (k : ℕ) (L : E → Finset ℕ) : Prop :=
    ∀ e ∈ S, (L e).card = k
  let Star {V E : Type} (ends : E → Sym2 V) (S : Finset E) (v : V) : Finset E :=
    S.filter (fun e => v ∈ ends e)
  let DegBound {V E : Type} (ends : E → Sym2 V) (S : Finset E) (k : ℕ) : Prop :=
    ∀ v : V, (Star ends S v).card ≤ k
  let Simple {V E : Type} (ends : E → Sym2 V) (S : Finset E) : Prop :=
    ∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1
  let Reg {V E : Type} (ends : E → Sym2 V) (S : Finset E) (k : ℕ) : Prop :=
    ∀ e ∈ S, (S.filter (fun f => ends f = ends e)).card = 1 ∧ ∀ v ∈ ends e, (Star ends S v).card = k
  let ActV {V E : Type} (ends : E → Sym2 V) (S : Finset E) : Finset V :=
    S.biUnion (fun e => (ends e).toFinset)
  let Conn {V E : Type} (ends : E → Sym2 V) (S : Finset E) : Prop :=
    S.Nonempty ∧ ∀ W ⊆ ActV ends S, W.Nonempty → W ≠ ActV ends S →
      (S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)).Nonempty
  let ConnOn {V E : Type} (ends : E → Sym2 V) (S : Finset E) (U : Finset V) : Prop :=
    U.Nonempty ∧ ∀ W ⊆ U, W.Nonempty → W ≠ U →
      ∃ e ∈ S, (∃ u ∈ W, u ∈ ends e) ∧ (∃ v ∈ U \ W, v ∈ ends e)
  let HasK4Minor {V E : Type} (ends : E → Sym2 V) (S : Finset E) : Prop :=
    ∃ B : Fin 4 → Finset V,
      (∀ i, B i ⊆ ActV ends S ∧ ConnOn ends S (B i)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∃ e ∈ S, (∃ u ∈ B i, u ∈ ends e) ∧ (∃ v ∈ B j, v ∈ ends e))
  let predFin : ∀ {d : ℕ}, Fin d → Fin d := fun {d} i =>
    ⟨(i.val + d - 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  let RotDeg {V E : Type} (ends : E → Sym2 V) (S : Finset E)
      (ρ : ∀ v : V, Fin (Star ends S v).card → E) : Prop :=
    ∀ v ∈ ActV ends S, Finset.univ.image (ρ v) = Star ends S v
  let OMapDeg {V E : Type} (ends : E → Sym2 V) (S : Finset E)
      (ρ : ∀ v : V, Fin (Star ends S v).card → E) (F : Type)
      (cr : ∀ v : V, Fin (Star ends S v).card → F) : Prop :=
    ∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u, v) →
      ∀ (i : Fin (Star ends S u).card) (j : Fin (Star ends S v).card),
        ρ u i = e → ρ v j = e →
        cr u i = cr v (predFin j) ∧ cr u (predFin i) = cr v j
  let PlMapDeg {V E : Type} (ends : E → Sym2 V) (S : Finset E)
      (ρ : ∀ v : V, Fin (Star ends S v).card → E) : Prop :=
    ∃ (F : Type) (_ : Fintype F) (cr : ∀ v : V, Fin (Star ends S v).card → F),
      OMapDeg ends S ρ F cr ∧
      (∀ f : F, ∃ v ∈ ActV ends S, ∃ i : Fin (Star ends S v).card, cr v i = f) ∧
      (ActV ends S).card + Fintype.card F = S.card + 2
  let CompCore : Prop :=
    AllL (fun _ E _ ends => ∀ (S : Finset E) (n : ℕ) (L : E → Finset ℕ),
      50 ≤ n → Even n →
      ¬ Nat.Prime (n - 1) → ¬ Nat.Prime (n + 1) → ¬ (Odd (n / 2) ∧ Nat.Prime (n / 2)) →
      Reg ends S (n - 1) → (ActV ends S).card = n → Exact S (n - 1) L → Sol ends S L)
  let AllKn (kFn : ℕ → ℕ) : Prop :=
    AllL (fun _ E _ ends => ∀ (S : Finset E) (n : ℕ) (L : E → Finset ℕ),
      2 ≤ n → Reg ends S (n - 1) → (ActV ends S).card = n → Exact S (kFn n) L → Sol ends S L)
  let EvenKn : Prop :=
    AllL (fun _ E _ ends => ∀ (S : Finset E) (n : ℕ) (L : E → Finset ℕ),
      2 ≤ n → Even n → Reg ends S (n - 1) → (ActV ends S).card = n → Exact S (n - 1) L → Sol ends S L)
  let P_W8_A1 : Prop :=
    AllL (fun _ E _ ends => ∀ (S : Finset E) (n : ℕ) (L : E → Finset ℕ),
      Simple ends S → (ActV ends S).card ≤ n → Exact S n L → Sol ends S L)
  let P_W8_A2 : Prop :=
    AllL (fun _ E _ ends =>
      (∀ (S : Finset E) (k : ℕ) (L : E → Finset ℕ),
        Simple ends S → ¬ HasK4Minor ends S → 3 ≤ k →
        DegBound ends S k → Exact S k L → Sol ends S L) ∧
      (∀ (S : Finset E) (k : ℕ) (L : E → Finset ℕ),
        Simple ends S → ¬ HasK4Minor ends S →
        Plain ends S k → Exact S k L → Sol ends S L))
  let P_W8_A3 : Prop :=
    AllL (fun V E _ ends =>
      ∀ (S : Finset E) (Δ : ℕ) (ρ : ∀ v : V, Fin (Star ends S v).card → E) (L : E → Finset ℕ),
        Conn ends S → Simple ends S → 12 ≤ Δ → DegBound ends S Δ →
        RotDeg ends S ρ → PlMapDeg ends S ρ → Exact S Δ L → Sol ends S L)
  exact
    (P_W8_A1 →
      AllKn (fun n => n) ∧
      (EvenKn → AllKn (fun n => if Even n then n - 1 else n)) ∧
      (CompCore → AllKn (fun n => if Even n then n - 1 else n))) ∧
    (P_W8_A2 →
      ((AllL (fun _ E _ ends => ∀ (S : Finset E) (L : E → Finset ℕ),
          Simple ends S → HasK4Minor ends S → Plain ends S 3 → Exact S 3 L → Sol ends S L)) →
       AllL (fun _ E _ ends => ∀ (S : Finset E) (L : E → Finset ℕ),
         Simple ends S → Plain ends S 3 → Exact S 3 L → Sol ends S L)) ∧
      ((AllL (fun _ E _ ends => ∀ (S : Finset E) (k : ℕ) (L : E → Finset ℕ),
          Simple ends S → 3 ≤ k → HasK4Minor ends S → Plain ends S k → Exact S k L → Sol ends S L)) →
       AllL (fun _ E _ ends => ∀ (S : Finset E) (k : ℕ) (L : E → Finset ℕ),
         Simple ends S → Plain ends S k → Exact S k L → Sol ends S L))) ∧
    (P_W8_A3 →
      AllL (fun V E _ ends =>
        ∀ (S : Finset E) (Δ : ℕ) (ρ : ∀ v : V, Fin (Star ends S v).card → E) (L : E → Finset ℕ),
          Conn ends S → Simple ends S →
          3 ≤ Δ → Δ ≤ 11 → ¬ Reg ends S Δ → DegBound ends S Δ →
          RotDeg ends S ρ → PlMapDeg ends S ρ →
          Plain ends S Δ → Exact S Δ L → Sol ends S L) →
      AllL (fun V E _ ends =>
        ∀ (S : Finset E) (Δ : ℕ) (ρ : ∀ v : V, Fin (Star ends S v).card → E) (L : E → Finset ℕ),
          Conn ends S → Simple ends S → DegBound ends S Δ →
          RotDeg ends S ρ → PlMapDeg ends S ρ →
          Plain ends S Δ → Exact S Δ L → Sol ends S L))) := by
  classical
  intro AllL Adj Proper Sol Plain Exact Star DegBound Simple Reg ActV Conn ConnOn HasK4Minor
    predFin RotDeg OMapDeg PlMapDeg CompCore AllKn EvenKn A1 A2 A3
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    have hAll : AllKn (fun n => n) := by
      intro V E _ ends hloop S n L hn hr hv hl
      exact ha V E ends hloop S n L (fun e he => (hr e he).1) hv.le hl
    refine ⟨hAll, ?_, ?_⟩
    · intro heven V E _ ends hloop S n L hn hr hv hl
      by_cases h : Even n
      · exact heven V E ends hloop S n L hn h hr hv (by simpa [h] using hl)
      · exact hAll V E ends hloop S n L hn hr hv (by simpa [h] using hl)
    · exact Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.1
  · intro ha
    constructor
    · intro hMinor V E _ ends hloop S L hs hp hl
      by_cases h : HasK4Minor ends S
      · exact hMinor V E ends hloop S L hs h hp hl
      · exact (ha V E ends hloop).2 S 3 L hs h hp hl
    · intro hMinor V E _ ends hloop S k L hs hp hl
      by_cases hk : k ≤ 2
      · exact (Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo V E ends hloop).1 S k L hk hp hl
      by_cases h : HasK4Minor ends S
      · exact hMinor V E ends hloop S k L hs (by omega) h hp hl
      · exact (ha V E ends hloop).2 S k L hs h hp hl
  · intro ha hMid V E _ ends hloop S Δ ρ L hc hs hd hrot hpl hp hl
    by_cases hsmall : Δ ≤ 2
    · exact (Conjectures.ListEdgeColouring.SmallIndexAndDegreeTwo V E ends hloop).1 S Δ L hsmall hp hl
    by_cases hlarge : 12 ≤ Δ
    · exact ha V E ends hloop S Δ ρ L hc hs hlarge hd hrot hpl hl
    by_cases hr : Reg ends S Δ
    swap
    · exact hMid V E ends hloop S Δ ρ L hc hs (by omega) (by omega) hr hd hrot hpl hp hl
    have hdEq (v : V) (hv : v ∈ ActV ends S) : (Star ends S v).card = Δ :=
      LecCross.degree (g := ends) hr hv
    have heven : Even (ActV ends S).card := LECDense.even_order (g := ends) hloop hr hp hc.1
    obtain ⟨o,ho⟩ := LECDense.order_exists (A := ActV ends S) rfl
    obtain ⟨e₀,he₀⟩ := hc.1
    obtain ⟨u₀,v₀,_,huv₀⟩ := LecCross.sympair (hloop e₀)
    have hu₀ : u₀ ∈ ActV ends S :=
      LecCross.vertex.mpr ⟨e₀, he₀, by rw [huv₀]; exact Sym2.mem_mk_left _ _⟩
    obtain ⟨F,iF,cr,hmap,hcover,heuler⟩ := hpl
    letI : Fintype F := iF
    letI : NeZero Δ := ⟨by omega⟩
    let ix (v : V) (hv : v ∈ ActV ends S) (i : Fin Δ) : Fin (Star ends S v).card :=
      Fin.cast (hdEq v hv).symm i
    let ρK (v : V) (i : Fin Δ) : E :=
      if hv : v ∈ ActV ends S then ρ v (ix v hv i) else e₀
    let f₀ : F := cr u₀ (ix u₀ hu₀ ⟨0, by omega⟩)
    let crK (v : V) (i : Fin Δ) : F :=
      if hv : v ∈ ActV ends S then cr v (ix v hv i) else f₀
    have ixInv (v : V) (hv : v ∈ ActV ends S) (i : Fin (Star ends S v).card) :
        ix v hv (Fin.cast (hdEq v hv) i) = i := by
      apply Fin.ext
      rfl
    have ixPred (v : V) (hv : v ∈ ActV ends S) (i : Fin Δ) :
        ix v hv (i - 1) = predFin (ix v hv i) := by
      apply Fin.ext
      change (i - 1).val = (i.val + (Star ends S v).card - 1) % (Star ends S v).card
      rw [hdEq v hv, Fin.val_sub, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < Δ)]
      congr 1
      omega
    have hrotK : ∀ v ∈ ActV ends S, Finset.univ.image (ρK v) = Star ends S v := by
      intro v hv
      rw [← hrot v hv]
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨ix v hv i, by simpa [ρK,hv] using hi⟩
      · rintro ⟨i,hi⟩
        refine ⟨Fin.cast (hdEq v hv) i, ?_⟩
        simpa [ρK,hv,ixInv] using hi
    have hmapK : ∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u,v) → ∀ i j : Fin Δ,
        ρK u i = e → ρK v j = e →
        crK u i = crK v (j - 1) ∧ crK u (i - 1) = crK v j := by
      intro e he u v huv hends i j hi hj
      have hu : u ∈ ActV ends S :=
        LecCross.vertex.mpr ⟨e, he, by rw [hends]; exact Sym2.mem_mk_left _ _⟩
      have hv : v ∈ ActV ends S :=
        LecCross.vertex.mpr ⟨e, he, by rw [hends]; exact Sym2.mem_mk_right _ _⟩
      have hi' : ρ u (ix u hu i) = e := by simpa [ρK,hu] using hi
      have hj' : ρ v (ix v hv j) = e := by simpa [ρK,hv] using hj
      have hh := hmap e he u v huv hends (ix u hu i) (ix v hv j) hi' hj'
      simpa [crK,hu,hv,ixPred] using hh
    have hcoverK : ∀ f : F, ∃ v ∈ ActV ends S, ∃ i : Fin Δ, crK v i = f := by
      intro f
      obtain ⟨v,hv,i,hi⟩ := hcover f
      refine ⟨v,hv,Fin.cast (hdEq v hv) i,?_⟩
      simpa [crK,hv,ixInv] using hi
    exact ((Conjectures.ListEdgeColouring.KasteleynEllinghamGoddynPlanarRegular V E ends hloop
      S Δ (ActV ends S).card o ρK hc hr heven ho hrotK ⟨F,iF,crK,hmapK,hcoverK,heuler⟩).2.2 hp).2 L hl

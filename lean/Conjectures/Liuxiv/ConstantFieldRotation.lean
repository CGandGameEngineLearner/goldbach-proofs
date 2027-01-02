import Mathlib.CategoryTheory.NatIso
noncomputable section
namespace Liuxiv.ConstantFieldRotation
open CategoryTheory
variable {C : Type} [Category C] (F : C ⥤ C) {n : ℕ}
def power : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | m + 1 => power m ⋙ F
structure Chain (n : ℕ) where
  X : Fin (n + 1) → C
  edge : ∀ j : Fin n, F.obj (X j.castSucc) ≅ X j.succ
def Frame (X : Chain F n) := ∀ i : Fin (n + 1), X.X i ≅ (power F i.val).obj (X.X 0)
def normal (X : Chain F n) (s : Frame F X) : Prop := s 0 = Iso.refl (X.X 0) ∧ ∀ j : Fin n, (X.edge j).hom ≫ (s j.succ).hom = F.map (s j.castSucc).hom
def moves (X Y : Chain F n) (b : X.X 0 ⟶ Y.X 0) (m : ∀ i, X.X i ⟶ Y.X i) : Prop := m 0 = b ∧ ∀ j : Fin n, (X.edge j).hom ≫ m j.succ = F.map (m j.castSucc) ≫ (Y.edge j).hom
def close (X : Chain F n) (s : Frame F X) := F.mapIso (s (Fin.last n))

private def frameStep (X : Chain F n) (j : Fin n)
    (s : X.X j.castSucc ≅ (power F j.castSucc.val).obj (X.X 0)) :
    X.X j.succ ≅ (power F j.succ.val).obj (X.X 0) :=
  (X.edge j).symm ≪≫ F.mapIso s

private def canonicalFrame (X : Chain F n) : Frame F X := fun i =>
  Fin.induction (motive := fun i => X.X i ≅ (power F i.val).obj (X.X 0))
    (Iso.refl _) (frameStep F X) i

private theorem canonicalFrame_normal (X : Chain F n) : normal F X (canonicalFrame F X) := by
  refine ⟨?_, ?_⟩
  · exact Fin.induction_zero (motive := fun i => X.X i ≅ (power F i.val).obj (X.X 0))
      (Iso.refl _) (frameStep F X)
  · intro j
    have step : canonicalFrame F X j.succ = frameStep F X j (canonicalFrame F X j.castSucc) :=
      Fin.induction_succ (motive := fun i => X.X i ≅ (power F i.val).obj (X.X 0))
        (Iso.refl _) (frameStep F X) j
    exact (congrArg (fun s => (X.edge j).hom ≫ s.hom) step).trans
      ((X.edge j).hom_inv_id_assoc _)

private theorem normal_unique (X : Chain F n) {s t : Frame F X}
    (hs : normal F X s) (ht : normal F X t) : s = t := by
  funext i
  apply Iso.ext
  refine Fin.induction (motive := fun i => (s i).hom = (t i).hom) ?_ ?_ i
  · exact congrArg Iso.hom (hs.1.trans ht.1.symm)
  · intro j ih
    apply (cancel_epi (X.edge j).hom).mp
    exact (hs.2 j).trans ((congrArg (fun f => F.map f) ih).trans (ht.2 j).symm)

private theorem edge_formula (X Y : Chain F n) (s : Frame F X) (t : Frame F Y)
    (hs : normal F X s) (ht : normal F Y t) (b : X.X 0 ⟶ Y.X 0)
    (m : ∀ i, X.X i ⟶ Y.X i) (j : Fin n)
    (prev : m j.castSucc ≫ (t j.castSucc).hom = (s j.castSucc).hom ≫ (power F j.castSucc.val).map b) :
    F.map (m j.castSucc) ≫ (Y.edge j).hom ≫ (t j.succ).hom =
      (X.edge j).hom ≫ (s j.succ).hom ≫ F.map ((power F j.castSucc.val).map b) := calc
  _ = F.map (m j.castSucc) ≫ F.map (t j.castSucc).hom :=
    congrArg (fun f => F.map (m j.castSucc) ≫ f) (ht.2 j)
  _ = F.map (m j.castSucc ≫ (t j.castSucc).hom) := (F.map_comp _ _).symm
  _ = F.map ((s j.castSucc).hom ≫ (power F j.castSucc.val).map b) :=
    congrArg (fun f => F.map f) prev
  _ = F.map (s j.castSucc).hom ≫ F.map ((power F j.castSucc.val).map b) := F.map_comp _ _
  _ = ((X.edge j).hom ≫ (s j.succ).hom) ≫ F.map ((power F j.castSucc.val).map b) :=
    congrArg (fun f => f ≫ F.map ((power F j.castSucc.val).map b)) (hs.2 j).symm
  _ = _ := Category.assoc _ _ _

private theorem moves_iff (X Y : Chain F n) (s : Frame F X) (t : Frame F Y)
    (hs : normal F X s) (ht : normal F Y t) (b : X.X 0 ⟶ Y.X 0)
    (m : ∀ i, X.X i ⟶ Y.X i) :
    moves F X Y b m ↔ ∀ i, m i ≫ (t i).hom = (s i).hom ≫ (power F i.val).map b := by
  have atZero : m 0 ≫ (t 0).hom = (s 0).hom ≫ b ↔ m 0 = b := by
    have left : m 0 ≫ (t 0).hom = m 0 :=
      (congrArg (fun f => m 0 ≫ f) (congrArg Iso.hom ht.1)).trans (Category.comp_id _)
    have right : (s 0).hom ≫ b = b :=
      (congrArg (fun f => f ≫ b) (congrArg Iso.hom hs.1)).trans (Category.id_comp _)
    exact ⟨fun h => left.symm.trans (h.trans right), fun h => left.trans (h.trans right.symm)⟩
  constructor
  · intro hm i
    refine Fin.induction (motive := fun i => m i ≫ (t i).hom = (s i).hom ≫ (power F i.val).map b)
      ?_ ?_ i
    · exact atZero.mpr hm.1
    · intro j ih
      apply (cancel_epi (X.edge j).hom).mp
      have commute : (X.edge j).hom ≫ m j.succ ≫ (t j.succ).hom =
          F.map (m j.castSucc) ≫ (Y.edge j).hom ≫ (t j.succ).hom :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (fun f => f ≫ (t j.succ).hom) (hm.2 j)).trans (Category.assoc _ _ _))
      exact commute.trans (edge_formula F X Y s t hs ht b m j ih)
  · intro h
    refine ⟨atZero.mp (h 0), ?_⟩
    intro j
    apply (cancel_mono (t j.succ).hom).mp
    calc
      _ = (X.edge j).hom ≫ m j.succ ≫ (t j.succ).hom := Category.assoc _ _ _
      _ = (X.edge j).hom ≫ (s j.succ).hom ≫ (power F j.succ.val).map b :=
        congrArg (fun f => (X.edge j).hom ≫ f) (h j.succ)
      _ = F.map (m j.castSucc) ≫ (Y.edge j).hom ≫ (t j.succ).hom :=
        (edge_formula F X Y s t hs ht b m j (h j.castSucc)).symm
      _ = _ := (Category.assoc _ _ _).symm

private theorem close_formula (X Y : Chain F n) (s : Frame F X) (t : Frame F Y)
    (b : X.X 0 ⟶ Y.X 0) (m : ∀ i, X.X i ⟶ Y.X i)
    (h : ∀ i, m i ≫ (t i).hom = (s i).hom ≫ (power F i.val).map b) :
    F.map (m (Fin.last n)) ≫ (close F Y t).hom =
      (close F X s).hom ≫ (power F (n + 1)).map b := calc
  _ = F.map (m (Fin.last n) ≫ (t (Fin.last n)).hom) := (F.map_comp _ _).symm
  _ = F.map ((s (Fin.last n)).hom ≫ (power F n).map b) :=
    congrArg (fun f => F.map f) (h (Fin.last n))
  _ = _ := F.map_comp _ _

theorem rotation (X : Chain F n) :
    (∃! s : Frame F X, normal F X s) ∧ ∀ (Y : Chain F n) (s : Frame F X) (t : Frame F Y),
      normal F X s → normal F Y t → ∀ b : X.X 0 ⟶ Y.X 0, (∃! m, moves F X Y b m) ∧
        ∀ m, moves F X Y b m →
          (∀ i, m i ≫ (t i).hom = (s i).hom ≫ (power F i.val).map b) ∧
          ∀ c : Y.X 0 ⟶ F.obj (X.X (Fin.last n)),
            c ≫ F.map (m (Fin.last n)) ≫ (close F Y t).hom =
              c ≫ (close F X s).hom ≫ (power F (n + 1)).map b := by
  refine ⟨⟨canonicalFrame F X, canonicalFrame_normal F X, fun _ h =>
    normal_unique F X h (canonicalFrame_normal F X)⟩, ?_⟩
  intro Y s t hs ht b
  let m : ∀ i, X.X i ⟶ Y.X i := fun i => (s i).hom ≫ (power F i.val).map b ≫ (t i).inv
  have hm : ∀ i, m i ≫ (t i).hom = (s i).hom ≫ (power F i.val).map b := by
    intro i
    simp [m, Category.assoc]
  refine ⟨⟨m, (moves_iff F X Y s t hs ht b m).mpr hm, ?_⟩, ?_⟩
  · intro other hother
    funext i
    apply (cancel_mono (t i).hom).mp
    exact ((moves_iff F X Y s t hs ht b other).mp hother i).trans (hm i).symm
  · intro other hother
    have h := (moves_iff F X Y s t hs ht b other).mp hother
    exact ⟨h, fun c => congrArg (fun f => c ≫ f) (close_formula F X Y s t b other h)⟩

theorem descent (X Y : Chain F n) (s : Frame F X) (t : Frame F Y)
    (hs : normal F X s) (ht : normal F Y t) (a : X.X 0 ⟶ F.obj (X.X (Fin.last n)))
    (b : Y.X 0 ⟶ F.obj (Y.X (Fin.last n))) : ∀ g : X.X 0 ≅ Y.X 0,
      (a ≫ (close F X s).hom ≫ (power F (n + 1)).map g.hom = g.hom ≫ b ≫ (close F Y t).hom) ↔
        ∃! z : ∀ i, X.X i ≅ Y.X i,
          moves F X Y g.hom (fun i => (z i).hom) ∧ a ≫ F.map (z (Fin.last n)).hom = g.hom ≫ b := by
  intro g
  have closing (z : ∀ i, X.X i ≅ Y.X i) (hz : moves F X Y g.hom (fun i => (z i).hom)) :
      a ≫ F.map (z (Fin.last n)).hom = g.hom ≫ b ↔
        a ≫ (close F X s).hom ≫ (power F (n + 1)).map g.hom = g.hom ≫ b ≫ (close F Y t).hom := by
    have frame := (moves_iff F X Y s t hs ht g.hom _).mp hz
    have h := close_formula F X Y s t g.hom _ frame
    have left : (a ≫ F.map (z (Fin.last n)).hom) ≫ (close F Y t).hom =
        a ≫ (close F X s).hom ≫ (power F (n + 1)).map g.hom :=
      (Category.assoc _ _ _).trans (congrArg (fun f => a ≫ f) h)
    have right : (g.hom ≫ b) ≫ (close F Y t).hom = g.hom ≫ b ≫ (close F Y t).hom :=
      Category.assoc _ _ _
    exact ⟨fun h => left.symm.trans ((congrArg (fun f => f ≫ (close F Y t).hom) h).trans right),
      fun h => (cancel_mono (close F Y t).hom).mp (left.trans (h.trans right.symm))⟩
  constructor
  · intro h
    let z : ∀ i, X.X i ≅ Y.X i := fun i => s i ≪≫ ((power F i.val).mapIso g ≪≫ (t i).symm)
    have hz : ∀ i, (z i).hom ≫ (t i).hom = (s i).hom ≫ (power F i.val).map g.hom := by
      intro i
      simp [z, Category.assoc]
    have hm := (moves_iff F X Y s t hs ht g.hom _).mpr hz
    refine ⟨z, ⟨hm, (closing z hm).mpr h⟩, ?_⟩
    intro other hother
    funext i
    apply Iso.ext
    apply (cancel_mono (t i).hom).mp
    exact ((moves_iff F X Y s t hs ht g.hom _).mp hother.1 i).trans (hz i).symm
  · rintro ⟨z, ⟨hz, hclose⟩, _⟩
    exact (closing z hz).mp hclose

theorem reconstruction (U : C) (a : U ⟶ (power F (n + 1)).obj U) :
    ∃ (X : Chain F n) (s : Frame F X) (g : X.X 0 ≅ U)
      (b : X.X 0 ⟶ F.obj (X.X (Fin.last n))),
      normal F X s ∧ b ≫ (close F X s).hom ≫ (power F (n + 1)).map g.hom = g.hom ≫ a := by
  let X : Chain F n := ⟨fun i => (power F i.val).obj U, fun _ => Iso.refl _⟩
  let s : Frame F X := fun _ => Iso.refl _
  refine ⟨X, s, Iso.refl _, a, ⟨rfl, ?_⟩, ?_⟩
  · intro j
    exact (Category.id_comp _).trans (F.map_id _).symm
  · change a ≫ F.map (𝟙 ((power F n).obj U)) ≫ (power F (n + 1)).map (𝟙 U) = 𝟙 U ≫ a
    calc
      _ = a ≫ 𝟙 ((power F (n + 1)).obj U) := by
        rw [Functor.map_id, Functor.map_id]
        exact congrArg (fun f => a ≫ f) (Category.id_comp (𝟙 ((power F (n + 1)).obj U)))
      _ = a := Category.comp_id a
      _ = _ := (Category.id_comp a).symm

variable {D : Type} [Category D] (G : D ⥤ D) (L : C ⥤ D) (δ : F ⋙ L ≅ L ⋙ G)
def change (X : Chain F n) : Chain G n where
  X i := L.obj (X.X i)
  edge j := (δ.app (X.X j.castSucc)).symm ≪≫ L.mapIso (X.edge j)

private def iteratedComparison : (k : ℕ) → power F k ⋙ L ≅ L ⋙ power G k
  | 0 => NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro x y f
      change L.map f ≫ 𝟙 (L.obj y) = 𝟙 (L.obj x) ≫ L.map f
      simp)
  | k + 1 => NatIso.ofComponents
      (fun x => δ.app ((power F k).obj x) ≪≫ G.mapIso ((iteratedComparison k).app x)) (by
      intro x y f
      let prev := iteratedComparison k
      have swap : L.map (F.map ((power F k).map f)) ≫ δ.hom.app ((power F k).obj y) =
          δ.hom.app ((power F k).obj x) ≫ G.map (L.map ((power F k).map f)) :=
        δ.hom.naturality ((power F k).map f)
      have natural : L.map ((power F k).map f) ≫ prev.hom.app y =
          prev.hom.app x ≫ (power G k).map (L.map f) := prev.hom.naturality f
      change L.map (F.map ((power F k).map f)) ≫
          δ.hom.app ((power F k).obj y) ≫ G.map (prev.hom.app y) =
        (δ.hom.app ((power F k).obj x) ≫ G.map (prev.hom.app x)) ≫ G.map ((power G k).map (L.map f))
      calc
        _ = (L.map (F.map ((power F k).map f)) ≫ δ.hom.app ((power F k).obj y)) ≫ G.map (prev.hom.app y) :=
          (Category.assoc _ _ _).symm
        _ = (δ.hom.app ((power F k).obj x) ≫ G.map (L.map ((power F k).map f))) ≫ G.map (prev.hom.app y) :=
          congrArg (fun h => h ≫ G.map (prev.hom.app y)) swap
        _ = δ.hom.app ((power F k).obj x) ≫ G.map (L.map ((power F k).map f) ≫ prev.hom.app y) :=
          (Category.assoc _ _ _).trans (congrArg (fun h => δ.hom.app ((power F k).obj x) ≫ h)
            (G.map_comp _ _).symm)
        _ = δ.hom.app ((power F k).obj x) ≫ G.map (prev.hom.app x ≫ (power G k).map (L.map f)) :=
          congrArg (fun h => δ.hom.app ((power F k).obj x) ≫ G.map h) natural
        _ = _ := (congrArg (fun h => δ.hom.app ((power F k).obj x) ≫ h) (G.map_comp _ _)).trans
          (Category.assoc _ _ _).symm)

private theorem comparison_map (k : ℕ) {A U : C} (f : A ⟶ (power F k).obj U) :
    δ.hom.app A ≫ G.map (L.map f ≫ (iteratedComparison F G L δ k).hom.app U) =
      L.map (F.map f) ≫ (iteratedComparison F G L δ (k + 1)).hom.app U := by
  let prev := iteratedComparison F G L δ k
  have swap : δ.hom.app A ≫ G.map (L.map f) =
      L.map (F.map f) ≫ δ.hom.app ((power F k).obj U) := (δ.hom.naturality f).symm
  change δ.hom.app A ≫ G.map (L.map f ≫ prev.hom.app U) =
    L.map (F.map f) ≫ δ.hom.app ((power F k).obj U) ≫ G.map (prev.hom.app U)
  calc
    _ = δ.hom.app A ≫ G.map (L.map f) ≫ G.map (prev.hom.app U) :=
      congrArg (fun h => δ.hom.app A ≫ h) (G.map_comp _ _)
    _ = (δ.hom.app A ≫ G.map (L.map f)) ≫ G.map (prev.hom.app U) := (Category.assoc _ _ _).symm
    _ = (L.map (F.map f) ≫ δ.hom.app ((power F k).obj U)) ≫ G.map (prev.hom.app U) :=
      congrArg (fun h => h ≫ G.map (prev.hom.app U)) swap
    _ = _ := Category.assoc _ _ _

private theorem changed_frame (X : Chain F n) (s : Frame F X)
    (t : Frame G (change F G L δ X)) (hs : normal F X s) (ht : normal G (change F G L δ X) t)
    (i : Fin (n + 1)) :
    (t i).hom = L.map (s i).hom ≫ (iteratedComparison F G L δ i.val).hom.app (X.X 0) := by
  let e := iteratedComparison F G L δ
  let u : Frame G (change F G L δ X) := fun i => L.mapIso (s i) ≪≫ (e i.val).app (X.X 0)
  have hu : normal G (change F G L δ X) u := by
    refine ⟨Iso.ext ?_, ?_⟩
    · change L.map (s 0).hom ≫ 𝟙 (L.obj (X.X 0)) = 𝟙 (L.obj (X.X 0))
      exact (Category.comp_id _).trans ((congrArg (fun z => L.map z.hom) hs.1).trans (L.map_id _))
    · intro j
      let edgeIso := δ.app (X.X j.castSucc)
      change (edgeIso.inv ≫ L.map (X.edge j).hom) ≫ (u j.succ).hom = G.map (u j.castSucc).hom
      have step : edgeIso.hom ≫ G.map (u j.castSucc).hom = L.map (X.edge j).hom ≫ (u j.succ).hom := by
        have h := comparison_map F G L δ j.castSucc.val (s j.castSucc).hom
        exact h.trans
          ((congrArg (fun f => L.map f ≫ (e j.succ.val).hom.app (X.X 0)) (hs.2 j).symm).trans
            ((congrArg (fun f => f ≫ (e j.succ.val).hom.app (X.X 0)) (L.map_comp _ _)).trans
              (Category.assoc _ _ _)))
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun f => edgeIso.inv ≫ f) step.symm).trans (edgeIso.inv_hom_id_assoc _))
  exact congrArg (fun frame => (frame i).hom) (normal_unique G (change F G L δ X) ht hu)

theorem baseChange (δ : F ⋙ L ≅ L ⋙ G) :
    ∃! e : ∀ i : ℕ, power F i ⋙ L ≅ L ⋙ power G i,
      (∀ x, (e 0).hom.app x = 𝟙 (L.obj x)) ∧
      (∀ i x, (e (i + 1)).hom.app x = δ.hom.app ((power F i).obj x) ≫ G.map ((e i).hom.app x)) ∧
      ∀ (m : ℕ) (X : Chain F m) (s : Frame F X) (t : Frame G (change F G L δ X)),
        normal F X s → normal G (change F G L δ X) t →
        ∀ a : X.X 0 ⟶ F.obj (X.X (Fin.last m)),
          L.map a ≫ δ.hom.app (X.X (Fin.last m)) ≫ (close G (change F G L δ X) t).hom =
            L.map (a ≫ (close F X s).hom) ≫ (e (m + 1)).hom.app (X.X 0) := by
  let e := iteratedComparison F G L δ
  refine ⟨e, ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro m X s t hs ht a
    have hframe := changed_frame F G L δ X s t hs ht (Fin.last m)
    have hlast := comparison_map F G L δ m (s (Fin.last m)).hom
    exact (congrArg (fun f => L.map a ≫ δ.hom.app (X.X (Fin.last m)) ≫ G.map f) hframe).trans
      ((congrArg (fun f => L.map a ≫ f) hlast).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun f => f ≫ (e (m + 1)).hom.app (X.X 0)) (L.map_comp _ _).symm)))
  · intro other hother
    funext k
    induction k with
    | zero => exact Iso.ext (NatTrans.ext (funext hother.1))
    | succ k ih =>
      apply Iso.ext
      apply NatTrans.ext
      funext x
      exact (hother.2.1 k x).trans
        (congrArg (fun z => δ.hom.app ((power F k).obj x) ≫ G.map (z.hom.app x)) ih)

end Liuxiv.ConstantFieldRotation
end

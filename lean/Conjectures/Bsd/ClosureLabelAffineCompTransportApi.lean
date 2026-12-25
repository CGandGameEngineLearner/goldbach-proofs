import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Classical

namespace E16AuxB
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.SeedC03

variable {R α β γ : Type*} [Ring R] [MetricSpace R]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private theorem event_map (L : Label R α) {f : α → β} (hf : Measurable f)
    {s : Set β} (hs : MeasurableSet s) :
    (L.map f).event s = L.event (f ⁻¹' s) := by
  unfold Label.map Label.mapMeasurable Label.ofEvent
  rw [dif_pos hf]
  simp only []
  exact if_pos hs

private theorem map_map (L : Label R α) {g : β → γ} {f : α → β}
    (hg : Measurable g) (hf : Measurable f) :
    (L.map f).map g = L.map (g ∘ f) :=
  Label.ext fun s hs => by
    rw [event_map _ hg hs, event_map _ hf (hg hs),
      event_map _ (hg.comp hf) hs, Set.preimage_comp]

private theorem map_id (L : Label R α) : L.map id = L :=
  Label.ext fun s hs => by rw [event_map _ measurable_id hs, Set.preimage_id]

private theorem event_const (x : α) {s : Set α} (hs : MeasurableSet s) :
    (Label.const R x).event s = if x ∈ s then 1 else 0 := by
  unfold Label.const Label.ofEvent
  simp only []
  exact if_pos hs

private theorem map_const (L : Label R α) (y : β) :
    L.map (fun _ => y) = Label.const R y :=
  Label.ext fun s hs => by
    rw [event_map L measurable_const hs, event_const y hs]
    by_cases hy : y ∈ s <;> simp [Set.preimage, hy, L.event_univ, L.event_empty]

variable {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] [Mul H] [MeasurableSpace H] [MeasurableMul₂ H]
  {L M N : Label R G}

private theorem isProd_map {K : Type*} [Mul K] [MeasurableSpace K]
    [MeasurableMul₂ K] (J : Label R α) {f g k : α → K}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (h : ∀ x, f x * g x = k x) :
    Label.IsProd (J.map f) (J.map g) (J.map k) :=
  ⟨J.map (fun x => (f x, g x)),
   by unfold Label.fst; rw [map_map _ measurable_fst (hf.prodMk hg)]; rfl,
   by unfold Label.snd; rw [map_map _ measurable_snd (hf.prodMk hg)]; rfl,
   by rw [map_map _ measurable_mul (hf.prodMk hg)]
      exact congrArg J.map (funext h)⟩

private theorem isProd_map_transport (h : Label.IsProd L M N)
    {f g k : G → H} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k)
    (he : ∀ x y, f x * g y = k (x * y)) :
    Label.IsProd (L.map f) (M.map g) (N.map k) := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  unfold Label.fst Label.snd
  rw [map_map _ hf measurable_fst, map_map _ hg measurable_snd,
    map_map _ hk measurable_mul]
  exact isProd_map J (hf.comp measurable_fst) (hg.comp measurable_snd)
    (hk.comp measurable_mul) (fun x => he x.1 x.2)

private theorem isProd_const_one_left (L : Label R G) :
    Label.IsProd (Label.const R 1) L L := by
  have h := isProd_map L measurable_const measurable_id measurable_id
    (fun x => one_mul x)
  rwa [map_const, map_id] at h

private theorem isProd_const_one_right (L : Label R G) :
    Label.IsProd L (Label.const R 1) L := by
  have h := isProd_map L measurable_id measurable_const measurable_id
    (fun x => mul_one x)
  rwa [map_const, map_id] at h

private theorem isProd_const_left_mul (L : Label R G) (x : G) :
    Label.IsProd (Label.const R x) L (L.map (x * ·)) := by
  have h := isProd_map L measurable_const measurable_id
    (measurable_const_mul x) (fun _ => rfl)
  rwa [map_const, map_id] at h

private theorem isProd_const_right_mul (L : Label R G) (x : G) :
    Label.IsProd L (Label.const R x) (L.map (· * x)) := by
  have h := isProd_map L measurable_id measurable_const
    (measurable_mul_const x) (fun _ => rfl)
  rwa [map_const, map_id] at h

private theorem isProd_left_translate (h : Label.IsProd L M N) (a : G) :
    Label.IsProd (L.map (a * ·)) M (N.map (a * ·)) := by
  have h' := isProd_map_transport h (measurable_const_mul a) measurable_id
    (measurable_const_mul a) (fun x y => mul_assoc a x y)
  rwa [map_id] at h'

private theorem isProd_right_translate (h : Label.IsProd L M N) (a : G) :
    Label.IsProd L (M.map (· * a)) (N.map (· * a)) := by
  have h' := isProd_map_transport h measurable_id (measurable_mul_const a)
    (measurable_mul_const a) (fun x y => (mul_assoc x y a).symm)
  rwa [map_id] at h'

private theorem isProd_conj (h : Label.IsProd L M N) (a : G) :
    Label.IsProd (L.map (fun x => a * x * a⁻¹))
      (M.map (fun x => a * x * a⁻¹)) (N.map (fun x => a * x * a⁻¹)) :=
  isProd_map_transport h
    ((measurable_const_mul a).mul_const a⁻¹)
    ((measurable_const_mul a).mul_const a⁻¹)
    ((measurable_const_mul a).mul_const a⁻¹)
    (fun x y => by group)


private theorem measurable_pow' (n : ℕ) : Measurable (fun x : G => x ^ n) := by
  induction n with
  | zero => simpa using (measurable_const : Measurable (fun _ : G => (1 : G)))
  | succ n ih =>
    have heq : (fun x : G => x ^ (n + 1)) = (fun x => x ^ n) * id :=
      funext fun x => pow_succ x n
    rw [heq]
    exact ih.mul measurable_id

private theorem isProd_pow_add (L : Label R G) (n m : ℕ) :
    Label.IsProd (L.map fun x => x ^ n) (L.map fun x => x ^ m)
      (L.map fun x => x ^ (n + m)) :=
  isProd_map L (measurable_pow' n) (measurable_pow' m)
    (measurable_pow' (n + m)) (fun x => (pow_add x n m).symm)

private theorem isProd_inv_cancel_right (L : Label R G) :
    Label.IsProd L (L.map Inv.inv) (Label.const R 1) := by
  have h := isProd_map L measurable_id measurable_inv
    (measurable_const : Measurable (fun _ : G => (1 : G)))
    (fun x => mul_inv_cancel x)
  rwa [map_id, map_const] at h

private theorem isProd_inv_cancel_left (L : Label R G) :
    Label.IsProd (L.map Inv.inv) L (Label.const R 1) := by
  have h := isProd_map L measurable_inv measurable_id
    (measurable_const : Measurable (fun _ : G => (1 : G)))
    (fun x => inv_mul_cancel x)
  rwa [map_id, map_const] at h

private theorem isProd_one_pow (L : Label R G) (n : ℕ) :
    Label.IsProd L (L.map fun x => x ^ n) (L.map fun x => x ^ (n + 1)) := by
  have h := isProd_map L measurable_id (measurable_pow' n)
    (measurable_pow' (n + 1)) (fun x => (pow_succ' x n).symm)
  rwa [map_id] at h

private theorem isProd_pow_one (L : Label R G) (n : ℕ) :
    Label.IsProd (L.map fun x => x ^ n) L (L.map fun x => x ^ (n + 1)) := by
  have h := isProd_map L (measurable_pow' n) measurable_id
    (measurable_pow' (n + 1)) (fun x => (pow_succ x n).symm)
  rwa [map_id] at h

private theorem isProd_conj_const_right (L : Label R G) (a : G) :
    Label.IsProd (L.map (a * ·)) (Label.const R a⁻¹)
      (L.map fun x => a * x * a⁻¹) := by
  have h := isProd_map L (measurable_const_mul a) measurable_const
    ((measurable_const_mul a).mul_const a⁻¹) (fun _ => rfl)
  rwa [map_const] at h

private theorem isProd_conj_const_left (L : Label R G) (a : G) :
    Label.IsProd (Label.const R a) (L.map (· * a⁻¹))
      (L.map fun x => a * x * a⁻¹) := by
  have h := isProd_map L (measurable_const : Measurable (fun _ : G => a))
    (measurable_mul_const a⁻¹)
    ((measurable_const_mul a).mul_const a⁻¹)
    (fun x => (mul_assoc a x a⁻¹).symm)
  rwa [map_const] at h

private theorem isProd_comm_swap {G' : Type*} [CommGroup G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    {L M N : Label R G'} (h : Label.IsProd L M N) :
    Label.IsProd M L N := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  refine ⟨J.map Prod.swap, ?_, ?_, ?_⟩
  · unfold Label.fst Label.snd
    rw [map_map _ measurable_fst measurable_swap]
    exact congrArg J.map (funext fun p => rfl)
  · unfold Label.fst Label.snd
    rw [map_map _ measurable_snd measurable_swap]
    exact congrArg J.map (funext fun p => rfl)
  · rw [map_map _ measurable_mul measurable_swap]
    exact congrArg J.map (funext fun p => mul_comm p.2 p.1)

private theorem isProd_inv_left' {G' : Type*} [Group G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    {L M N : Label R G'} (h : Label.IsProd L M N) :
    Label.IsProd (L.map Inv.inv) N M := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  have e : (J.fst).map Inv.inv = J.map (fun x => x.1⁻¹) := by
    unfold Label.fst; rw [map_map _ measurable_inv measurable_fst]; rfl
  rw [e]
  exact isProd_map J (measurable_inv.comp measurable_fst) measurable_mul
    measurable_snd (fun x => inv_mul_cancel_left _ _)

private theorem isProd_inv_right' {G' : Type*} [Group G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    {L M N : Label R G'} (h : Label.IsProd L M N) :
    Label.IsProd N (M.map Inv.inv) L := by
  obtain ⟨J, rfl, rfl, rfl⟩ := h
  have e : (J.snd).map Inv.inv = J.map (fun x => x.2⁻¹) := by
    unfold Label.snd; rw [map_map _ measurable_inv measurable_snd]; rfl
  rw [e]
  exact isProd_map J measurable_mul (measurable_inv.comp measurable_snd)
    measurable_fst (fun x => mul_inv_cancel_right _ _)



private theorem measurable_pow_gen {G' : Type*} [Group G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] (n : ℕ) :
    Measurable (fun x : G' => x ^ n) := by
  induction n with
  | zero => simpa using (measurable_const : Measurable (fun _ : G' => (1 : G')))
  | succ n ih =>
    have heq : (fun x : G' => x ^ (n + 1)) = (fun x => x ^ n) * id :=
      funext fun x => pow_succ x n
    rw [heq]
    exact ih.mul measurable_id

private theorem measurable_zpow_gen {G' : Type*} [Group G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G'] (n : ℤ) :
    Measurable (fun x : G' => x ^ n) := by
  cases n with
  | ofNat k => simpa using measurable_pow_gen k
  | negSucc k =>
    have heq : (fun x : G' => x ^ (Int.negSucc k)) =
        fun x => (x ^ (k + 1))⁻¹ :=
      funext fun x => zpow_negSucc x k
    rw [heq]
    exact measurable_inv.comp (measurable_pow_gen (k + 1))

private theorem isProd_zpow_add (L : Label R G) (n m : ℤ) :
    Label.IsProd (L.map fun x => x ^ n) (L.map fun x => x ^ m)
      (L.map fun x => x ^ (n + m)) :=
  isProd_map L (measurable_zpow_gen n) (measurable_zpow_gen m)
    (measurable_zpow_gen (n + m)) (fun x => (zpow_add x n m).symm)

private theorem isProd_zpow_one (L : Label R G) (n : ℤ) :
    Label.IsProd (L.map fun x => x ^ n) L (L.map fun x => x ^ (n + 1)) := by
  have h := isProd_map L (measurable_zpow_gen n) measurable_id
    (measurable_zpow_gen (n + 1))
    (fun x => (zpow_add_one x n).symm)
  rwa [map_id] at h

private theorem isProd_one_zpow (L : Label R G) (n : ℤ) :
    Label.IsProd L (L.map fun x => x ^ n) (L.map fun x => x ^ (n + 1)) := by
  have h := isProd_map L measurable_id (measurable_zpow_gen n)
    (measurable_zpow_gen (n + 1))
    (fun x => by simpa [add_comm] using (zpow_one_add x n).symm)
  rwa [map_id] at h

private theorem map_zpow_neg_one (L : Label R G) :
    L.map (fun x => x ^ (-1 : ℤ)) = L.map Inv.inv :=
  congrArg L.map (funext fun x => by simp)

private theorem isProd_zpow_inv_cancel_right (L : Label R G) (n : ℤ) :
    Label.IsProd (L.map fun x => x ^ n) (L.map fun x => x ^ (-n))
      (Label.const R 1) := by
  have h := isProd_map L (measurable_zpow_gen n) (measurable_zpow_gen (-n))
    (measurable_const : Measurable (fun _ : G => (1 : G)))
    (fun x => by rw [← zpow_add x n (-n)]; simp)
  rwa [map_const] at h

private theorem isProd_zpow_inv_cancel_left (L : Label R G) (n : ℤ) :
    Label.IsProd (L.map fun x => x ^ (-n)) (L.map fun x => x ^ n)
      (Label.const R 1) := by
  have h := isProd_map L (measurable_zpow_gen (-n)) (measurable_zpow_gen n)
    (measurable_const : Measurable (fun _ : G => (1 : G)))
    (fun x => by rw [← zpow_add x (-n) n]; simp)
  rwa [map_const] at h

private theorem isProd_pow_transport {G' : Type*} [CommGroup G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    {L M N : Label R G'} (h : Label.IsProd L M N) (n : ℕ) :
    Label.IsProd (L.map fun x => x ^ n) (M.map fun x => x ^ n)
      (N.map fun x => x ^ n) :=
  isProd_map_transport h (measurable_pow_gen n) (measurable_pow_gen n)
    (measurable_pow_gen n) (fun x y => (mul_pow x y n).symm)

private theorem isProd_zpow_transport {G' : Type*} [CommGroup G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    {L M N : Label R G'} (h : Label.IsProd L M N) (n : ℤ) :
    Label.IsProd (L.map fun x => x ^ n) (M.map fun x => x ^ n)
      (N.map fun x => x ^ n) :=
  isProd_map_transport h (measurable_zpow_gen n) (measurable_zpow_gen n)
    (measurable_zpow_gen n) (fun x y => (mul_zpow x y n).symm)

private theorem isProd_inv_all' {G' : Type*} [Group G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    {L M N : Label R G'} (h : Label.IsProd L M N) :
    Label.IsProd (M.map Inv.inv) (L.map Inv.inv) (N.map Inv.inv) :=
  isProd_inv_left' (isProd_inv_right' (isProd_inv_left' h))



private theorem isProd_gauge_right (h : Label.IsProd L M N) (a : G) :
    Label.IsProd (L.map (· * a)) (M.map (a⁻¹ * ·)) N := by
  have h' := isProd_map_transport h (measurable_mul_const a)
    (measurable_const_mul a⁻¹) measurable_id (fun x y => by simp only [id_eq]; group)
  rwa [map_id] at h'

private theorem isProd_gauge_right_inv (h : Label.IsProd L M N) (a : G) :
    Label.IsProd (L.map (· * a⁻¹)) (M.map (a * ·)) N := by
  have h' := isProd_gauge_right h a⁻¹
  rwa [inv_inv] at h'

private theorem isProd_gauge_conj (h : Label.IsProd L M N) (a : G) :
    Label.IsProd (L.map (a * ·)) (M.map (· * a⁻¹))
      (N.map fun x => a * x * a⁻¹) :=
  isProd_map_transport h (measurable_const_mul a) (measurable_mul_const a⁻¹)
    ((measurable_const_mul a).mul_const a⁻¹) (fun x y => by group)

private theorem map_pow_comp (L : Label R G) (n m : ℕ) :
    (L.map fun x => x ^ n).map (fun x => x ^ m) =
      L.map fun x => x ^ (n * m) := by
  rw [map_map _ (measurable_pow_gen m) (measurable_pow_gen n)]
  exact congrArg L.map (funext fun x => (pow_mul x n m).symm)

private theorem map_zpow_comp (L : Label R G) (n m : ℤ) :
    (L.map fun x => x ^ n).map (fun x => x ^ m) =
      L.map fun x => x ^ (n * m) := by
  rw [map_map _ (measurable_zpow_gen m) (measurable_zpow_gen n)]
  exact congrArg L.map (funext fun x => (zpow_mul x n m).symm)

private theorem map_inv_inv (L : Label R G) :
    (L.map Inv.inv).map Inv.inv = L := by
  rw [map_map _ measurable_inv measurable_inv]
  have he : (Inv.inv ∘ Inv.inv : G → G) = id :=
    funext fun x => inv_inv x
  rw [he, map_id]

private theorem map_left_translate_comp (L : Label R G) (a b : G) :
    (L.map (a * ·)).map (b * ·) = L.map ((b * a) * ·) := by
  rw [map_map _ (measurable_const_mul b) (measurable_const_mul a)]
  exact congrArg L.map (funext fun x => (mul_assoc b a x).symm)

private theorem map_right_translate_comp (L : Label R G) (a b : G) :
    (L.map (· * a)).map (· * b) = L.map (· * (a * b)) := by
  rw [map_map _ (measurable_mul_const b) (measurable_mul_const a)]
  exact congrArg L.map (funext fun x => mul_assoc x a b)

private theorem map_conj_comp (L : Label R G) (a b : G) :
    (L.map fun x => a * x * a⁻¹).map (fun x => b * x * b⁻¹) =
      L.map fun x => (b * a) * x * (b * a)⁻¹ := by
  rw [map_map _ ((measurable_const_mul b).mul_const b⁻¹)
    ((measurable_const_mul a).mul_const a⁻¹)]
  exact congrArg L.map (funext fun x => by simp only [Function.comp_apply]; group)

private theorem map_inv_pow (L : Label R G) (n : ℕ) :
    (L.map Inv.inv).map (fun x => x ^ n) =
      (L.map fun x => x ^ n).map Inv.inv := by
  rw [map_map _ (measurable_pow_gen n) measurable_inv,
    map_map _ measurable_inv (measurable_pow_gen n)]
  exact congrArg L.map (funext fun x => inv_pow x n)

private theorem map_zpow_neg (L : Label R G) (n : ℤ) :
    L.map (fun x => x ^ (-n)) = (L.map fun x => x ^ n).map Inv.inv := by
  rw [map_map _ measurable_inv (measurable_zpow_gen n)]
  exact congrArg L.map (funext fun x => zpow_neg x n)


private theorem isProd_gauge_comm {G' : Type*} [CommGroup G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    {L M N : Label R G'} (h : Label.IsProd L M N) (a : G') :
    Label.IsProd (L.map (· * a)) (M.map (· * a⁻¹)) N := by
  have h' := isProd_gauge_right h a
  have he : M.map (a⁻¹ * ·) = M.map (· * a⁻¹) :=
    congrArg M.map (funext fun x => mul_comm a⁻¹ x)
  rwa [he] at h'



private theorem measurable_affine (a b : G) :
    Measurable (fun x : G => a * x * b) :=
  (measurable_const_mul a).mul_const b

private theorem map_affine_comp (L : Label R G) (a b c d : G) :
    (L.map (fun x => a * x * b)).map (fun x => c * x * d) =
      L.map (fun x => (c * a) * x * (b * d)) := by
  rw [map_map _ (measurable_affine c d) (measurable_affine a b)]
  exact congrArg L.map (funext fun x => by
    simp only [Function.comp_apply]; group)

private theorem map_affine_inv (L : Label R G) (a b : G) :
    (L.map (fun x => a * x * b)).map Inv.inv =
      (L.map Inv.inv).map (fun x => b⁻¹ * x * a⁻¹) := by
  rw [map_map _ measurable_inv (measurable_affine a b),
    map_map _ (measurable_affine b⁻¹ a⁻¹) measurable_inv]
  exact congrArg L.map (funext fun x => by
    simp only [Function.comp_apply, Inv.inv]; group)

private theorem map_inv_affine (L : Label R G) (a b : G) :
    (L.map Inv.inv).map (fun x => a * x * b) =
      L.map (fun x => a * x⁻¹ * b) := by
  rw [map_map _ (measurable_affine a b) measurable_inv]
  exact congrArg L.map (funext fun x => rfl)

private theorem map_left_translate_inv (L : Label R G) (a : G) :
    (L.map (a * ·)).map Inv.inv = (L.map Inv.inv).map (· * a⁻¹) := by
  rw [map_map _ measurable_inv (measurable_const_mul a),
    map_map _ (measurable_mul_const a⁻¹) measurable_inv]
  exact congrArg L.map (funext fun x => by
    simp only [Function.comp_apply, Inv.inv]; group)

private theorem map_right_translate_inv (L : Label R G) (a : G) :
    (L.map (· * a)).map Inv.inv = (L.map Inv.inv).map (a⁻¹ * ·) := by
  rw [map_map _ measurable_inv (measurable_mul_const a),
    map_map _ (measurable_const_mul a⁻¹) measurable_inv]
  exact congrArg L.map (funext fun x => by
    simp only [Function.comp_apply, Inv.inv]; group)

private theorem map_conj_inv (L : Label R G) (a : G) :
    (L.map (fun x => a * x * a⁻¹)).map Inv.inv =
      (L.map Inv.inv).map (fun x => a * x * a⁻¹) := by
  rw [map_map _ measurable_inv (measurable_affine a a⁻¹),
    map_map _ (measurable_affine a a⁻¹) measurable_inv]
  exact congrArg L.map (funext fun x => by
    simp only [Function.comp_apply, Inv.inv]; group)

private theorem isProd_affine_transport (h : Label.IsProd L M N)
    (a b c : G) :
    Label.IsProd (L.map (fun x => a * x * c))
      (M.map (fun y => c⁻¹ * y * b)) (N.map (fun z => a * z * b)) :=
  isProd_map_transport h (measurable_affine a c)
    (measurable_affine c⁻¹ b) (measurable_affine a b)
    (fun x y => by group)

private theorem map_const_apply {β' : Type*} [MeasurableSpace β']
    (x : α) {f : α → β'} (hf : Measurable f) :
    (Label.const R x).map f = Label.const R (f x) :=
  Label.ext fun s hs => by
    rw [event_map _ hf hs, event_const x (hf hs), event_const (f x) hs]
    by_cases hx : f x ∈ s <;> simp [hx]

private theorem isProd_const_const (a b : G) :
    Label.IsProd (Label.const R a) (Label.const R b)
      (Label.const R (a * b)) := by
  have h := isProd_const_right_mul (Label.const R a) b
  rwa [map_const_apply a (measurable_mul_const b)] at h

private theorem isProd_affine_const_right (L : Label R G) (a b c : G) :
    Label.IsProd (L.map (fun x => a * x * b)) (Label.const R c)
      (L.map (fun x => a * x * (b * c))) := by
  have h := isProd_const_right_mul (L.map (fun x => a * x * b)) c
  rw [map_map _ (measurable_mul_const c) (measurable_affine a b)] at h
  have he : ((· * c) ∘ (fun x => a * x * b)) =
      (fun x => a * x * (b * c)) :=
    funext fun x => by simp only [Function.comp_apply]; group
  rwa [he] at h

private theorem isProd_const_affine_left (L : Label R G) (a b c : G) :
    Label.IsProd (Label.const R a) (L.map (fun x => b * x * c))
      (L.map (fun x => (a * b) * x * c)) := by
  have h := isProd_const_left_mul (L.map (fun x => b * x * c)) a
  rw [map_map _ (measurable_const_mul a) (measurable_affine b c)] at h
  have he : ((a * ·) ∘ (fun x => b * x * c)) =
      (fun x => (a * b) * x * c) :=
    funext fun x => by simp only [Function.comp_apply]; group
  rwa [he] at h

private theorem map_affine_comm {G' : Type*} [CommGroup G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    (L : Label R G') (a b : G') :
    L.map (fun x => a * x * b) = L.map ((a * b) * ·) :=
  congrArg L.map (funext fun x => by
    rw [mul_assoc, mul_comm x b, ← mul_assoc])

private theorem isProd_affine_comm {G' : Type*} [CommGroup G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    {L M N : Label R G'} (h : Label.IsProd L M N) (a b c d : G') :
    Label.IsProd (L.map (fun x => a * x * b))
      (M.map (fun y => c * y * d))
      (N.map (fun z => (a * c) * z * (b * d))) := by
  have hmeas : ∀ p q : G', Measurable (fun x : G' => p * x * q) :=
    fun p q => (measurable_const_mul p).mul_const q
  refine isProd_map_transport h (hmeas a b) (hmeas c d)
    (hmeas (a * c) (b * d)) (fun x y => ?_)
  simp only [mul_assoc]
  rw [← mul_assoc b c (y * d), mul_comm b c, mul_assoc c b (y * d),
    ← mul_assoc x c (b * (y * d)), mul_comm x c,
    mul_assoc c x (b * (y * d)), ← mul_assoc b y d, mul_comm b y,
    mul_assoc y b d]



private theorem map_comp_eq (L : Label R G) {f g h : G → G}
    (hg : Measurable g) (hf : Measurable f)
    (he : ∀ x, g (f x) = h x) :
    (L.map f).map g = L.map h := by
  rw [map_map L hg hf]
  exact congrArg L.map (funext fun x => he x)

private theorem map_left_right_translate (L : Label R G) (a b : G) :
    (L.map (a * ·)).map (· * b) = L.map (fun x => a * x * b) :=
  map_comp_eq L (measurable_mul_const b) (measurable_const_mul a)
    (fun x => by group)


private theorem map_conj_right_translate (L : Label R G) (a : G) :
    (L.map (fun x => a * x * a⁻¹)).map (· * a) = L.map (a * ·) :=
  map_comp_eq L (measurable_mul_const a) (measurable_affine a a⁻¹)
    (fun x => by group)

private theorem map_left_inv_conj (L : Label R G) (a : G) :
    (L.map (a⁻¹ * ·)).map (fun x => a * x * a⁻¹) =
      L.map (· * a⁻¹) :=
  map_comp_eq L (measurable_affine a a⁻¹) (measurable_const_mul a⁻¹)
    (fun x => by group)

private theorem map_affine_left_translate (L : Label R G)
    (a b c : G) :
    (L.map (fun x => a * x * b)).map (c * ·) =
      L.map (fun x => (c * a) * x * b) :=
  map_comp_eq L (measurable_const_mul c) (measurable_affine a b)
    (fun x => by group)

private theorem map_affine_right_translate (L : Label R G)
    (a b c : G) :
    (L.map (fun x => a * x * b)).map (· * c) =
      L.map (fun x => a * x * (b * c)) :=
  map_comp_eq L (measurable_mul_const c) (measurable_affine a b)
    (fun x => by group)



private theorem map_affine_inv_affine (L : Label R G) (a b : G) :
    (L.map (fun x => a * x * b)).map (fun x => a⁻¹ * x * b⁻¹) = L := by
  have h := map_comp_eq L (measurable_affine a⁻¹ b⁻¹)
    (measurable_affine a b) (h := id) (fun x => by
      simp only [id_eq]; group)
  rwa [map_id] at h


private theorem isProd_left_right_affine (h : Label.IsProd L M N)
    (a b : G) :
    Label.IsProd (L.map (a * ·)) (M.map (· * b))
      (N.map (fun z => a * z * b)) :=
  isProd_map_transport h (measurable_const_mul a)
    (measurable_mul_const b) (measurable_affine a b)
    (fun x y => by group)

private theorem isProd_conj_left (h : Label.IsProd L M N) (a : G) :
    Label.IsProd (L.map (fun x => a * x * a⁻¹)) (M.map (a * ·))
      (N.map (a * ·)) :=
  isProd_map_transport h (measurable_affine a a⁻¹)
    (measurable_const_mul a) (measurable_const_mul a)
    (fun x y => by group)

private theorem isProd_right_inv_conj (h : Label.IsProd L M N)
    (a : G) :
    Label.IsProd (L.map (· * a⁻¹)) (M.map (fun y => a * y * a⁻¹))
      (N.map (· * a⁻¹)) :=
  isProd_map_transport h (measurable_mul_const a⁻¹)
    (measurable_affine a a⁻¹) (measurable_mul_const a⁻¹)
    (fun x y => by group)

private theorem affine_eq_left_mul {G' : Type*} [CommGroup G']
    (a b x : G') : a * x * b = (a * b) * x := by
  rw [mul_assoc, mul_comm x b, ← mul_assoc]

private theorem measurable_affine_gen {G' : Type*} [Group G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] (a b : G') :
    Measurable (fun x : G' => a * x * b) :=
  (measurable_const_mul a).mul_const b

private theorem map_comp_eq_gen {G' : Type*} [Group G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    (L : Label R G') {f g h : G' → G'}
    (hg : Measurable g) (hf : Measurable f)
    (he : ∀ x, g (f x) = h x) :
    (L.map f).map g = L.map h := by
  rw [map_map L hg hf]
  exact congrArg L.map (funext fun x => he x)

private theorem map_affine_pow_comm {G' : Type*} [CommGroup G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    (L : Label R G') (a b : G') (n : ℕ) :
    (L.map (fun x => a * x * b)).map (fun x => x ^ n) =
      L.map (fun x => (a * b) ^ n * x ^ n) :=
  map_comp_eq_gen L (measurable_pow_gen n) (measurable_affine_gen a b)
    (fun x => by rw [affine_eq_left_mul a b x, mul_pow])

private theorem map_pow_affine_comm {G' : Type*} [CommGroup G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    (L : Label R G') (a b : G') (n : ℕ) :
    (L.map (fun x => x ^ n)).map (fun x => a * x * b) =
      L.map (fun x => (a * b) * x ^ n) :=
  map_comp_eq_gen L (measurable_affine_gen a b) (measurable_pow_gen n)
    (fun x => affine_eq_left_mul a b (x ^ n))

private theorem map_affine_zpow_comm {G' : Type*} [CommGroup G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    (L : Label R G') (a b : G') (k : ℤ) :
    (L.map (fun x => a * x * b)).map (fun x => x ^ k) =
      L.map (fun x => (a * b) ^ k * x ^ k) :=
  map_comp_eq_gen L (measurable_zpow_gen k) (measurable_affine_gen a b)
    (fun x => by rw [affine_eq_left_mul a b x, mul_zpow])

private theorem isProd_pow_affine_comm {G' : Type*} [CommGroup G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    {L M N : Label R G'} (h : Label.IsProd L M N)
    (a b c d : G') (n : ℕ) :
    Label.IsProd (L.map (fun x => a * x ^ n * b))
      (M.map (fun y => c * y ^ n * d))
      (N.map (fun z => ((a * b) * (c * d)) * z ^ n)) := by
  have hmeas : ∀ p q : G', Measurable (fun x : G' => p * x ^ n * q) :=
    fun p q => ((measurable_const_mul p).comp
      (measurable_pow_gen n)).mul_const q
  refine isProd_map_transport h (hmeas a b) (hmeas c d)
    ((measurable_const_mul ((a * b) * (c * d))).comp
      (measurable_pow_gen n)) (fun x y => ?_)
  rw [affine_eq_left_mul a b (x ^ n), affine_eq_left_mul c d (y ^ n),
    mul_pow, mul_mul_mul_comm]

private theorem isProd_zpow_affine_comm {G' : Type*} [CommGroup G']
    [MeasurableSpace G'] [MeasurableMul₂ G'] [MeasurableInv G']
    {L M N : Label R G'} (h : Label.IsProd L M N)
    (a b c d : G') (k : ℤ) :
    Label.IsProd (L.map (fun x => a * x ^ k * b))
      (M.map (fun y => c * y ^ k * d))
      (N.map (fun z => ((a * b) * (c * d)) * z ^ k)) := by
  have hmeas : ∀ p q : G', Measurable (fun x : G' => p * x ^ k * q) :=
    fun p q => ((measurable_const_mul p).comp
      (measurable_zpow_gen k)).mul_const q
  refine isProd_map_transport h (hmeas a b) (hmeas c d)
    ((measurable_const_mul ((a * b) * (c * d))).comp
      (measurable_zpow_gen k)) (fun x y => ?_)
  rw [affine_eq_left_mul a b (x ^ k), affine_eq_left_mul c d (y ^ k),
    mul_zpow, mul_mul_mul_comm]


end E16AuxB

theorem Conjectures.Bsd.ClosureLabelAffineCompTransportApi : (((∀ {R : Type} [Ring R] [MetricSpace R] {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (a b : G), (L.map (a * ·)).map (· * b) = L.map (fun x => a * x * b)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (a : G), (L.map (fun x => a * x * a⁻¹)).map (· * a) = L.map (a * ·)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (a : G), (L.map (a⁻¹ * ·)).map (fun x => a * x * a⁻¹) = L.map (· * a⁻¹)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (a b c : G), (L.map (fun x => a * x * b)).map (c * ·) = L.map (fun x => (c * a) * x * b)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (a b c : G), (L.map (fun x => a * x * b)).map (· * c) = L.map (fun x => a * x * (b * c))) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (a b : G), (L.map (fun x => a * x * b)).map (fun x => a⁻¹ * x * b⁻¹) = L) ∧ (∀ {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label R G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → ∀ a b : G, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map (a * ·)) (M.map (· * b)) (N.map (fun x => a * x * b))) ∧ (∀ {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label R G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → ∀ a : G, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map (fun x => a * x * a⁻¹)) (M.map (a * ·)) (N.map (a * ·))) ∧ (∀ {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label R G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → ∀ a : G, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map (· * a⁻¹)) (M.map (fun x => a * x * a⁻¹)) (N.map (· * a⁻¹)))) ∧ (∀ {R : Type} [Ring R] [MetricSpace R] {G : Type} [CommGroup G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G], (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (a b : G) (n : ℕ), (L.map (fun x => a * x * b)).map (fun x => x ^ n) = L.map (fun x => (a * b) ^ n * x ^ n)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (a b : G) (n : ℕ), (L.map (fun x => x ^ n)).map (fun x => a * x * b) = L.map (fun x => (a * b) * x ^ n)) ∧ (∀ (L : Conjectures.Bsd.RadcomMegaC07C08.Label R G) (a b : G) (k : ℤ), (L.map (fun x => a * x * b)).map (fun x => x ^ k) = L.map (fun x => (a * b) ^ k * x ^ k)) ∧ (∀ {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label R G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → ∀ (a b c d : G) (n : ℕ), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map (fun x => a * x ^ n * b)) (M.map (fun y => c * y ^ n * d)) (N.map (fun z => ((a * b) * (c * d)) * z ^ n))) ∧ (∀ {L M N : Conjectures.Bsd.RadcomMegaC07C08.Label R G}, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd L M N → ∀ (a b c d : G) (k : ℤ), Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd (L.map (fun x => a * x ^ k * b)) (M.map (fun y => c * y ^ k * d)) (N.map (fun z => ((a * b) * (c * d)) * z ^ k)))) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] [C.Tensor] {X : C.Ob} {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (L : Conjectures.Bsd.RadcomMegaC07C08.Label (X * X).End G) (U : Conjectures.Bsd.RadcomMegaC07C08.Label X.End G), L.Splits U → (∀ a b : G, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd ((U.tensorRight X).map (a * ·)) (L.map (· * b)) ((U.tensorLeft X).map (fun x => a * x * b))) ∧ (∀ a : G, Conjectures.Bsd.RadcomMegaC07C08.Label.IsProd ((U.tensorRight X).map (fun x => a * x * a⁻¹)) (L.map (a * ·)) ((U.tensorLeft X).map (a * ·))) ∧ (∀ a b : G, (((U.tensorRight X).map (fun x => a * x * b)).map (fun x => a⁻¹ * x * b⁻¹) = (U.tensorRight X)) ∧ ((L.map (fun x => a * x * b)).map (fun x => a⁻¹ * x * b⁻¹) = L) ∧ (((U.tensorLeft X).map (fun x => a * x * b)).map (fun x => a⁻¹ * x * b⁻¹) = (U.tensorLeft X)))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ G _ _ _ _
    refine ⟨(by intro L a b; exact E16AuxB.map_left_right_translate L a b),
      (by intro L a; exact E16AuxB.map_conj_right_translate L a),
      (by intro L a; exact E16AuxB.map_left_inv_conj L a),
      (by intro L a b c; exact E16AuxB.map_affine_left_translate L a b c),
      (by intro L a b c; exact E16AuxB.map_affine_right_translate L a b c),
      (by intro L a b; exact E16AuxB.map_affine_inv_affine L a b),
      (by intro L M N h a b; exact E16AuxB.isProd_left_right_affine h a b),
      (by intro L M N h a; exact E16AuxB.isProd_conj_left h a),
      (by intro L M N h a; exact E16AuxB.isProd_right_inv_conj h a)⟩
  · intro R _ _ G _ _ _ _
    refine ⟨(by intro L a b n; exact E16AuxB.map_affine_pow_comm L a b n),
      (by intro L a b n; exact E16AuxB.map_pow_affine_comm L a b n),
      (by intro L a b k; exact E16AuxB.map_affine_zpow_comm L a b k),
      (by intro L M N h a b c d n; exact E16AuxB.isProd_pow_affine_comm h a b c d n),
      (by intro L M N h a b c d k; exact E16AuxB.isProd_zpow_affine_comm h a b c d k)⟩
  · intro C _ _ _ X G _ _ _ _ L U h
    unfold Conjectures.Bsd.RadcomMegaC07C08.Label.Splits at h
    refine ⟨(by intro a b; exact E16AuxB.isProd_left_right_affine h a b),
      (by intro a; exact E16AuxB.isProd_conj_left h a),
      (by intro a b; exact ⟨E16AuxB.map_affine_inv_affine _ a b, E16AuxB.map_affine_inv_affine _ a b, E16AuxB.map_affine_inv_affine _ a b⟩)⟩

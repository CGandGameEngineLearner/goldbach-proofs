import Mathlib

namespace HqqIC

/-- Evaluate a code at an assignment of all natural-number indices. -/
def ev {R : Type*} [CommRing R] (v : ℕ → R) (p : List (ℤ × List ℕ)) : R :=
  (p.map fun t => (t.1 : R) * (t.2.map v).prod).sum

theorem ev_append {R : Type*} [CommRing R] (v : ℕ → R) (p q : List (ℤ × List ℕ)) :
    ev v (p ++ q) = ev v p + ev v q := by
  simp [ev]

theorem ev_rename {R : Type*} [CommRing R] (v : ℕ → R) (g : ℕ → ℕ) (p : List (ℤ × List ℕ)) :
    ev v (p.map fun t => (t.1, t.2.map g)) = ev (fun i => v (g i)) p := by
  simp [ev, Function.comp_def]

theorem ev_flatMap {R : Type*} [CommRing R] {α : Type*} (v : ℕ → R) (l : List α)
    (F : α → List (ℤ × List ℕ)) : ev v (l.flatMap F) = (l.map fun a => ev v (F a)).sum := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => rw [List.flatMap_cons, ev_append, ih, List.map_cons, List.sum_cons]

def mulCode (c : List (ℤ × List ℕ)) : List (ℤ × List ℕ) :=
  c.flatMap fun t1 => c.map fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2)

theorem ev_mulCode {R : Type*} [CommRing R] (v : ℕ → R) (c : List (ℤ × List ℕ)) :
    ev v (mulCode c) = ev v c * ev v c := by
  unfold mulCode
  rw [ev_flatMap]
  have h : ∀ t1 : ℤ × List ℕ, ev v (c.map fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2)) =
      ((t1.1 : R) * (t1.2.map v).prod) * ev v c := by
    intro t1
    unfold ev
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t2 _
    simp only [Function.comp_apply, Int.cast_mul, List.map_append, List.prod_append]
    ring
  simp only [h]
  rw [List.sum_map_mul_right]
  rfl

theorem exists_code {k : ℕ} (P : MvPolynomial (Fin k) ℤ) :
    ∃ L : List (ℤ × List ℕ), ∀ u : ℕ → ℚ,
      ev u L = MvPolynomial.aeval (fun i : Fin k => u i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨[(a, [])], fun u => by simp [ev]⟩
  | add p q hp hq =>
    obtain ⟨Lp, hLp⟩ := hp
    obtain ⟨Lq, hLq⟩ := hq
    exact ⟨Lp ++ Lq, fun u => by rw [ev_append, hLp, hLq, map_add]⟩
  | mul_X p i hp =>
    obtain ⟨Lp, hLp⟩ := hp
    refine ⟨Lp.map fun t => (t.1, (i : ℕ) :: t.2), fun u => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, ← hLp]
    unfold ev
    rw [List.map_map, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, List.map_cons, List.prod_cons]
    ring

noncomputable def polyOf (n : ℕ) (p : List (ℤ × List ℕ)) : MvPolynomial (Fin n) ℤ :=
  (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then
    (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum

def ext {R : Type*} [Zero R] (n : ℕ) (x : Fin n → R) : ℕ → R :=
  fun i => if h : i < n then x ⟨i, h⟩ else 0

theorem aeval_polyOf {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → R) (p : List (ℤ × List ℕ)) :
    MvPolynomial.aeval x (polyOf n p) = ev (ext n x) p := by
  have e : ∀ i : ℕ, MvPolynomial.aeval x (if h : i < n then
      (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0) = ext n x i := by
    intro i
    unfold ext
    split_ifs <;> simp
  unfold polyOf ev
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [Function.comp_apply, map_mul, MvPolynomial.aeval_C, map_list_prod, List.map_map]
  simp only [Function.comp_def, e]
  simp

theorem eval_polyOf (n : ℕ) (x : Fin n → ℤ) (p : List (ℤ × List ℕ)) :
    MvPolynomial.eval x (polyOf n p) = ev (ext n x) p := by
  have e : ∀ i : ℕ, MvPolynomial.eval x (if h : i < n then
      (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0) = ext n x i := by
    intro i
    unfold ext
    split_ifs <;> simp
  unfold polyOf ev
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [Function.comp_apply, map_mul, MvPolynomial.eval_C, map_list_prod, List.map_map]
  simp only [Function.comp_def, e]
  simp

theorem ev_cast (z : ℕ → ℤ) (p : List (ℤ × List ℕ)) :
    ((ev z p : ℤ) : ℚ) = ev (fun i => (z i : ℚ)) p := by
  unfold ev
  rw [Int.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [Int.cast_list_prod, List.map_map, Function.comp_def]

def mulNat (a b : ℕ) : ℕ := 2 * (((a + 1) / 2) * ((b + 1) / 2)) - (a + b) % 2

theorem mulNat_primrec : Primrec₂ mulNat := by
  have h1 : Primrec (fun p : ℕ × ℕ => (p.1 + 1) / 2) :=
    Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) (Primrec.const 2)
  have h2 : Primrec (fun p : ℕ × ℕ => (p.2 + 1) / 2) :=
    Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) (Primrec.const 2)
  have h3 : Primrec (fun p : ℕ × ℕ => (p.1 + p.2) % 2) :=
    Primrec.nat_mod.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 2)
  exact Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp h1 h2)) h3

theorem encode_int_mul (x y : ℤ) :
    Equiv.intEquivNat (x * y) = mulNat (Equiv.intEquivNat x) (Equiv.intEquivNat y) := by
  have h1 : ∀ a : ℕ, Equiv.intEquivNat (Int.ofNat a) = 2 * a := fun a => rfl
  have h2 : ∀ a : ℕ, Equiv.intEquivNat (Int.negSucc a) = 2 * a + 1 := fun a => rfl
  have h3 : ∀ k : ℕ, Equiv.intEquivNat (Int.negOfNat k) = 2 * k - 1 := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      show Equiv.intEquivNat (Int.negSucc k) = _
      rw [h2]
      omega
  rcases x with a | a <;> rcases y with b | b
  · show Equiv.intEquivNat (Int.ofNat (a * b)) = mulNat (2 * a) (2 * b)
    rw [h1]
    unfold mulNat
    have e1 : (2 * a + 1) / 2 = a := by omega
    have e2 : (2 * b + 1) / 2 = b := by omega
    have e3 : (2 * a + 2 * b) % 2 = 0 := by omega
    rw [e1, e2, e3, Nat.sub_zero]
  · show Equiv.intEquivNat (Int.negOfNat (a * Nat.succ b)) = mulNat (2 * a) (2 * b + 1)
    rw [h3]
    unfold mulNat
    have e1 : (2 * a + 1) / 2 = a := by omega
    have e2 : (2 * b + 1 + 1) / 2 = b + 1 := by omega
    have e3 : (2 * a + (2 * b + 1)) % 2 = 1 := by omega
    rw [e1, e2, e3]
  · show Equiv.intEquivNat (Int.negOfNat (Nat.succ a * b)) = mulNat (2 * a + 1) (2 * b)
    rw [h3]
    unfold mulNat
    have e1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
    have e2 : (2 * b + 1) / 2 = b := by omega
    have e3 : (2 * a + 1 + 2 * b) % 2 = 1 := by omega
    rw [e1, e2, e3]
  · show Equiv.intEquivNat (Int.ofNat (Nat.succ a * Nat.succ b)) = mulNat (2 * a + 1) (2 * b + 1)
    rw [h1]
    unfold mulNat
    have e1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
    have e2 : (2 * b + 1 + 1) / 2 = b + 1 := by omega
    have e3 : (2 * a + 1 + (2 * b + 1)) % 2 = 0 := by omega
    rw [e1, e2, e3, Nat.sub_zero]

theorem int_mul_primrec : Primrec₂ (fun a b : ℤ => a * b) := by
  have h : Primrec (fun p : ℤ × ℤ => Denumerable.ofNat ℤ
      (mulNat (Encodable.encode p.1) (Encodable.encode p.2))) :=
    (Primrec.ofNat ℤ).comp
      (mulNat_primrec.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))
  refine h.of_eq ?_
  rintro ⟨x, y⟩
  show Denumerable.ofNat ℤ (mulNat (Encodable.encode x) (Encodable.encode y)) = x * y
  rw [← Denumerable.ofNat_encode (x * y)]
  congr 1
  exact (encode_int_mul x y).symm

theorem mulCode_primrec : Primrec mulCode := by
  have h : Primrec₂ (fun (c : List (ℤ × List ℕ)) (t1 : ℤ × List ℕ) =>
      c.map fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2)) := by
    refine Primrec.list_map (f := fun q : List (ℤ × List ℕ) × (ℤ × List ℕ) => q.1)
      (g := fun (q : List (ℤ × List ℕ) × (ℤ × List ℕ)) (t2 : ℤ × List ℕ) =>
        (q.2.1 * t2.1, q.2.2 ++ t2.2)) Primrec.fst ?_
    exact Primrec.pair
      (int_mul_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_flatMap Primrec.id h

def renCode (g : ℕ → ℕ) (p : List (ℤ × List ℕ)) : List (ℤ × List ℕ) :=
  p.map fun t => (t.1, t.2.map g)

def compile (m : ℕ) (L : List (ℤ × List ℕ)) (d : ℕ × List (ℤ × List ℕ)) : List (ℤ × List ℕ) :=
  mulCode (renCode (fun i => (m + 1) * i) d.2) ++
    (List.range d.1).flatMap (fun j => renCode (fun k => (m + 1) * j + k) L)

theorem renMul_primrec (m : ℕ) :
    Primrec (fun p : List (ℤ × List ℕ) => renCode (fun i => (m + 1) * i) p) := by
  unfold renCode
  refine Primrec.list_map (f := fun p : List (ℤ × List ℕ) => p)
    (g := fun (_ : List (ℤ × List ℕ)) (t : ℤ × List ℕ) => (t.1, t.2.map fun i => (m + 1) * i)) Primrec.id ?_
  refine Primrec.pair (Primrec.fst.comp Primrec.snd) ?_
  refine Primrec.list_map (f := fun q : List (ℤ × List ℕ) × (ℤ × List ℕ) => q.2.2)
    (g := fun (_ : List (ℤ × List ℕ) × (ℤ × List ℕ)) (i : ℕ) => (m + 1) * i) (Primrec.snd.comp Primrec.snd) ?_
  exact Primrec.nat_mul.comp (Primrec.const (m + 1)) Primrec.snd

theorem renBlocks_primrec (m : ℕ) (L : List (ℤ × List ℕ)) :
    Primrec (fun n : ℕ => (List.range n).flatMap (fun j => renCode (fun k => (m + 1) * j + k) L)) := by
  unfold renCode
  refine Primrec.list_flatMap (f := fun n : ℕ => List.range n)
    (g := fun (_ : ℕ) (j : ℕ) => L.map fun t => (t.1, t.2.map fun k => (m + 1) * j + k)) Primrec.list_range ?_
  refine Primrec.list_map (f := fun _ : ℕ × ℕ => L)
    (g := fun (q : ℕ × ℕ) (t : ℤ × List ℕ) => (t.1, t.2.map fun k => (m + 1) * q.2 + k)) (Primrec.const L) ?_
  refine Primrec.pair (Primrec.fst.comp Primrec.snd) ?_
  refine Primrec.list_map (f := fun r : (ℕ × ℕ) × (ℤ × List ℕ) => r.2.2)
    (g := fun (r : (ℕ × ℕ) × (ℤ × List ℕ)) (k : ℕ) => (m + 1) * r.1.2 + k) (Primrec.snd.comp Primrec.snd) ?_
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const (m + 1)) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    Primrec.snd

theorem compile_primrec (m : ℕ) (L : List (ℤ × List ℕ)) : Primrec (compile m L) :=
  Primrec.list_append.comp (mulCode_primrec.comp ((renMul_primrec m).comp Primrec.snd))
    ((renBlocks_primrec m L).comp Primrec.fst)

theorem list_sum_eq_zero_of_nonneg {l : List ℚ} (h : ∀ x ∈ l, 0 ≤ x) (hs : l.sum = 0) :
    ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    rw [List.sum_cons] at hs
    have ha : 0 ≤ a := h a List.mem_cons_self
    have hl : 0 ≤ l.sum := List.sum_nonneg (fun x hx => h x (List.mem_cons_of_mem a hx))
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · linarith
    · exact ih (fun x hx => h x (List.mem_cons_of_mem a hx)) (by linarith) x hx

theorem main_equiv (m : ℕ) (P : MvPolynomial (Fin (m+1)) ℤ)
    (hP : ∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0)
      ↔ ∃ z : ℤ, (z:ℚ) = q))
    (L : List (ℤ × List ℕ))
    (hL : ∀ u : ℕ → ℚ, ev u L = MvPolynomial.aeval (fun i : Fin (m+1) => u i) (P ^ 2))
    (n : ℕ) (p : List (ℤ × List ℕ)) :
    (∃ x : Fin n → ℤ, MvPolynomial.eval x (polyOf n p) = 0) ↔
    (∃ y : Fin (n * (m+1)) → ℚ,
      MvPolynomial.aeval y (polyOf (n * (m+1)) (compile m L (n, p))) = 0) := by
  have key : ∀ v : ℕ → ℚ, ev v (compile m L (n, p)) =
      ev (fun i => v ((m+1) * i)) p * ev (fun i => v ((m+1) * i)) p +
      ((List.range n).map fun j =>
        (MvPolynomial.aeval (fun i : Fin (m+1) => v ((m+1) * j + i)) P) ^ 2).sum := by
    intro v
    simp only [compile, renCode, ev_append, ev_mulCode, ev_rename, ev_flatMap, hL, map_pow]
  constructor
  · rintro ⟨x, hx⟩
    have hw : ∀ j : Fin n, ∃ w : Fin m → ℚ,
        MvPolynomial.aeval (Fin.cons (x j : ℚ) w : Fin (m+1) → ℚ) P = 0 :=
      fun j => (hP (x j)).2 ⟨x j, rfl⟩
    choose w hw using hw
    let G : ℕ → Fin (m+1) → ℚ := fun j =>
      if h : j < n then (Fin.cons (x ⟨j, h⟩ : ℚ) (w ⟨j, h⟩) : Fin (m+1) → ℚ) else 0
    let V : ℕ → ℚ := fun i => G (i / (m+1)) ⟨i % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    have hVG : ∀ j : ℕ, ∀ i : Fin (m+1), V ((m+1) * j + i) = G j i := by
      intro j i
      have e1 : ((m+1) * j + i) / (m+1) = j := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt i.2,
          Nat.zero_add]
      have e2 : ((m+1) * j + i) % (m+1) = i := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
      show G (((m+1) * j + i) / (m+1)) ⟨((m+1) * j + i) % (m+1), _⟩ = G j i
      congr 1
      exact Fin.ext e2
    refine ⟨fun i => V i, ?_⟩
    have hV : ext (n * (m+1)) (fun i : Fin (n * (m+1)) => V i) = V := by
      funext i
      unfold ext
      split_ifs with h
      · rfl
      · have h' : ¬ (i / (m+1) < n) := by
          rw [not_lt, Nat.le_div_iff_mul_le (by omega : 0 < m + 1)]
          omega
        show 0 = G (i / (m+1)) _
        simp only [G, dif_neg h', Pi.zero_apply]
    rw [aeval_polyOf, hV, key]
    have h1 : (fun i => V ((m+1) * i)) = fun i => ((ext n x i : ℤ) : ℚ) := by
      funext i
      have := hVG i 0
      simp only [Fin.val_zero, Nat.add_zero] at this
      rw [this]
      simp only [G, ext]
      split_ifs with h
      · simp
      · simp
    have h2 : ∀ j ∈ List.range n,
        (MvPolynomial.aeval (fun i : Fin (m+1) => V ((m+1) * j + i)) P) ^ 2 = 0 := by
      intro j hj
      rw [List.mem_range] at hj
      have : (fun i : Fin (m+1) => V ((m+1) * j + i)) =
          (Fin.cons (x ⟨j, hj⟩ : ℚ) (w ⟨j, hj⟩) : Fin (m+1) → ℚ) := by
        funext i
        rw [hVG j i]
        simp only [G, dif_pos hj]
      rw [this, hw]
      ring
    rw [h1, ← ev_cast, ← eval_polyOf, hx,
      List.sum_eq_zero (fun z hz => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
        exact h2 j hj)]
    simp
  · rintro ⟨y, hy⟩
    rw [aeval_polyOf, key] at hy
    set v := ext (n * (m+1)) y with hv
    have hterm : ∀ x ∈ (List.range n).map (fun j =>
        (MvPolynomial.aeval (fun i : Fin (m+1) => v ((m+1) * j + i)) P) ^ 2), 0 ≤ x := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
      positivity
    have hSnn := List.sum_nonneg hterm
    have hAA := mul_self_nonneg (ev (fun i => v ((m+1) * i)) p)
    have hA : ev (fun i => v ((m+1) * i)) p = 0 := by
      have : ev (fun i => v ((m+1) * i)) p * ev (fun i => v ((m+1) * i)) p = 0 := by linarith
      exact mul_self_eq_zero.1 this
    have hS : ((List.range n).map (fun j =>
        (MvPolynomial.aeval (fun i : Fin (m+1) => v ((m+1) * j + i)) P) ^ 2)).sum = 0 := by
      linarith
    have hj : ∀ j < n, ∃ z : ℤ, (z : ℚ) = v ((m+1) * j) := by
      intro j hjn
      have h0 := list_sum_eq_zero_of_nonneg hterm hS _
        (List.mem_map.2 ⟨j, List.mem_range.2 hjn, rfl⟩)
      have h1 : MvPolynomial.aeval (fun i : Fin (m+1) => v ((m+1) * j + i)) P = 0 :=
        pow_eq_zero_iff (two_ne_zero) |>.1 h0
      apply (hP (v ((m+1) * j))).1
      refine ⟨fun k => v ((m+1) * j + (k + 1)), ?_⟩
      have hfun : (Fin.cons (v ((m+1) * j)) (fun k : Fin m => v ((m+1) * j + (k + 1))) :
          Fin (m+1) → ℚ) = fun i : Fin (m+1) => v ((m+1) * j + i) := by
        funext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp
        · simp [Fin.val_succ]
      rw [hfun]
      exact h1
    choose z hz using fun j : Fin n => hj j j.2
    refine ⟨z, ?_⟩
    rw [eval_polyOf]
    have hc : (fun i => ((ext n z i : ℤ) : ℚ)) = fun i => v ((m+1) * i) := by
      funext i
      unfold ext
      split_ifs with h
      · exact hz ⟨i, h⟩
      · have h' : ¬ ((m+1) * i < n * (m+1)) := by
          rw [not_lt, Nat.mul_comm n]
          exact Nat.mul_le_mul_left (m+1) (not_lt.1 h)
        rw [hv]
        unfold ext
        rw [dif_neg h', Int.cast_zero]
    have := ev_cast (ext n z) p
    rw [hc, hA] at this
    exact_mod_cast this

end HqqIC

theorem Conjectures.CenterManuscripts.HqqIntegerCompiler : (by
  classical
  exact let C := List (ℤ × List ℕ); let poly := fun (n : ℕ) (p : C) => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; let Q := fun d : ℕ × C => ∃ x : Fin d.1 → ℚ, MvPolynomial.aeval x (poly d.1 d.2) = 0; let I := fun d : ℕ × C => ∃ x : Fin d.1 → ℤ, MvPolynomial.eval x (poly d.1 d.2) = 0; ∀ m : ℕ, ∀ P : MvPolynomial (Fin (m+1)) ℤ, (∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0) ↔ ∃ z : ℤ, (z:ℚ) = q)) → ∃ f : ℕ × C → C, Primrec f ∧ ∀ d : ℕ × C, (I d ↔ Q (d.1*(m+1),f d))) := by
  intro C poly Q I m P hP
  obtain ⟨L, hL⟩ := HqqIC.exists_code (P ^ 2)
  refine ⟨HqqIC.compile m L, HqqIC.compile_primrec m L, ?_⟩
  rintro ⟨n, p⟩
  exact HqqIC.main_equiv m P hP L hL n p

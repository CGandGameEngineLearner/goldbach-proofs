import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesDir1

/-!
Direction (2) of Lemma lines24: an integral circuit solution gives forms `p, q` passing all
tests, with all coefficients divisible by `2^(2k+1)` and `q(1,0,0) = 0`.
-/

namespace SurfaceCore

open MvPolynomial

namespace LCfg

noncomputable section

variable (C : LCfg)

/-- Integer value of a quadratic. -/
def qz (f : Quad) (x : ℤ) : ℤ := f.a * x ^ 2 + f.b * x + f.c

theorem qz_cast (f : Quad) (x : ℤ) : ((qz f x : ℤ) : ℚ) = f.ev x := by
  simp [qz, Quad.ev]

/-- Gate data. -/
structure GD where
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  F1 : ℤ
  F2 : ℤ
  F3 : ℤ

def GD.l1 (G : GD) : ℤ := mh G.w2 - mh G.w3
def GD.l2 (G : GD) : ℤ := mh G.w3 - mh G.w1
def GD.l3 (G : GD) : ℤ := mh G.w1 - mh G.w2
def GD.N (G : GD) : ℤ := G.l1 * G.l2 * G.l3
def GD.Pm (G : GD) : ℤ := G.F1 * G.l2 - G.F2 * G.l1
def GD.Pn (G : GD) : ℤ := mh G.w1 * G.F2 * G.l1 - G.F1 * G.l2 * mh G.w2

theorem GD.interp (G : GD) (hs : G.F1 + G.F2 + G.F3 = 0) :
    G.l1 * (G.Pm * mh G.w1 + G.Pn) = G.F1 * G.N ∧ G.l2 * (G.Pm * mh G.w2 + G.Pn) = G.F2 * G.N ∧
      G.l3 * (G.Pm * mh G.w3 + G.Pn) = G.F3 * G.N := by
  have h3 : G.F3 = -G.F1 - G.F2 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [GD.l1, GD.l2, GD.l3, GD.N, GD.Pm, GD.Pn] <;>
    (try rw [h3]) <;> ring

theorem N_dvd_Dd (a b c : ℕ) (ha : a ∈ C.R) (hb : b ∈ C.R) (hc : c ∈ C.R)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (mh b - mh c) * (mh c - mh a) * (mh a - mh b) ∣ C.Dd := by
  unfold Dd
  rw [← Finset.prod_product' (f := fun x y => if x = y then (1 : ℤ) else mh y - mh x)]
  set G : ℕ × ℕ → ℤ := fun p => if p.1 = p.2 then 1 else mh p.2 - mh p.1
  have hS : ({(c, b), (a, c), (b, a)} : Finset (ℕ × ℕ)) ⊆ C.R ×ˢ C.R := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [Finset.mem_product, *]
  have := Finset.prod_dvd_prod_of_subset _ _ G hS
  convert this using 1
  rw [Finset.prod_insert (by simp; exact ⟨fun h => absurd h hca, fun h => absurd h.symm hbc⟩),
    Finset.prod_insert (by simp; tauto), Finset.prod_singleton]
  simp only [G, hab, hbc, hca, Ne.symm hab, Ne.symm hbc, Ne.symm hca, if_false]
  ring

/-- Wire values on lines. -/
def xW (xZ : Fin C.n → ℤ) (i : ℕ) : ℤ := if h : i < C.n then xZ ⟨i, h⟩ else 0

/-- Gate data of gate `u`. -/
def gd (xZ : Fin C.n → ℤ) (u : Fin C.gs.length) : GD :=
  ⟨(C.gs.get u).i1.val, (C.gs.get u).i2.val, (C.gs.get u).i3.val,
    qz (C.gs.get u).f1 (xZ (C.gs.get u).i1), qz (C.gs.get u).f2 (xZ (C.gs.get u).i2),
    qz (C.gs.get u).f3 (xZ (C.gs.get u).i3)⟩

/-- `D / N`. -/
def Kg (xZ : Fin C.n → ℤ) (u : Fin C.gs.length) : ℤ := C.Dd / (C.gd xZ u).N

/-- The linear form of gate `u`, without the factor `L`. -/
def lpoly (xZ : Fin C.n → ℤ) (u : Fin C.gs.length) : P3 :=
  MvPolynomial.C (C.Kg xZ u * (C.gd xZ u).Pm) * X 0 +
    MvPolynomial.C (C.Kg xZ u * ((C.gd xZ u).Pn - (C.gd xZ u).Pm * mh (C.opl u))) * X 2

/-- The form `p`. -/
def pF (xZ : Fin C.n → ℤ) : P3 :=
  MvPolynomial.C C.Lc * ∑ i ∈ C.R, MvPolynomial.C (C.Dd * C.xW xZ i) * Hf C.R i

/-- The form `q`. -/
def qF (xZ : Fin C.n → ℤ) : P3 :=
  MvPolynomial.C C.Lc * (X 1 * ∑ u : Fin C.gs.length, C.lpoly xZ u * Hf C.J (C.opl u))

theorem gd_mem (xZ : Fin C.n → ℤ) (u : Fin C.gs.length) :
    (C.gd xZ u).w1 ∈ C.R ∧ (C.gd xZ u).w2 ∈ C.R ∧ (C.gd xZ u).w3 ∈ C.R := by
  have h1 := (C.gs.get u).i1.isLt
  have h2 := (C.gs.get u).i2.isLt
  have h3 := (C.gs.get u).i3.isLt
  have := C.hn
  simp only [gd, C.mem_R]
  omega

theorem gd_dist (xZ : Fin C.n → ℤ) (u : Fin C.gs.length) :
    (C.gd xZ u).w1 ≠ (C.gd xZ u).w2 ∧ (C.gd xZ u).w2 ≠ (C.gd xZ u).w3 ∧
      (C.gd xZ u).w3 ≠ (C.gd xZ u).w1 := by
  have hd := C.hdist _ (List.get_mem C.gs u)
  simp only [gd]
  refine ⟨fun e => hd.1 (Fin.ext e), fun e => hd.2.2 (Fin.ext e), fun e => hd.2.1 (Fin.ext e.symm)⟩

theorem Dd_eq (xZ : Fin C.n → ℤ) (u : Fin C.gs.length) :
    C.Dd = (C.gd xZ u).N * C.Kg xZ u := by
  obtain ⟨h1, h2, h3⟩ := C.gd_mem xZ u
  obtain ⟨d1, d2, d3⟩ := C.gd_dist xZ u
  have := C.N_dvd_Dd _ _ _ h1 h2 h3 d1 d2 d3
  unfold Kg
  rw [Int.mul_ediv_cancel' (by simpa [GD.N, GD.l1, GD.l2, GD.l3] using this)]

theorem opl_inj {u v : Fin C.gs.length} (h : C.opl u = C.opl v) : u = v := by
  unfold opl at h; exact Fin.ext (by omega)

theorem opl_mem (u : Fin C.gs.length) : C.opl u ∈ C.J := by
  have := u.isLt; have := C.hg
  rw [C.mem_J]; unfold opl; omega

theorem qF_eval (xZ : Fin C.n → ℤ) (w : ℕ) (u : Fin C.gs.length) :
    eval (ipt w (C.opl u)) (C.qF xZ) = C.Lc * (mh w * mh (C.opl u)) *
      (C.Kg xZ u * ((C.gd xZ u).Pm * mh w + (C.gd xZ u).Pn)) *
      ∏ h ∈ C.J.erase (C.opl u), (mh w - mh h) * (mh (C.opl u) - mh h) := by
  rw [qF, map_mul, eval_C, map_mul, map_sum, Finset.sum_eq_single u]
  · rw [map_mul, Hf, eval_prod_Lf]
    simp only [lpoly, ipt, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    ring
  · intro v _ hv
    rw [map_mul, Hf, map_prod]
    rw [Finset.prod_eq_zero (i := C.opl u) (Finset.mem_erase.mpr
      ⟨fun e => hv (C.opl_inj e).symm, C.opl_mem u⟩) (Lf_ipt_right w (C.opl u)), mul_zero]
  · simp

theorem pF_eval (xZ : Fin C.n → ℤ) (w j : ℕ) (hw : w ∈ C.R) :
    eval (ipt w j) (C.pF xZ) = C.Bs * C.xW xZ w * C.om w * C.pi' w j := by
  rw [pF, map_mul, eval_C, sum_Hf_eval _ _ _ _ hw, Finset.prod_mul_distrib]
  unfold Bs om pi'
  ring

set_option maxHeartbeats 800000 in
theorem gate_test (xZ : Fin C.n → ℤ) (hg : ∀ g ∈ C.gs, g.holds (fun i => (xZ i : ℚ)))
    (u : Fin C.gs.length) (e : ℕ) : ∀ τ ∈ C.gTests u, τ.val (C.pF xZ) (C.qF xZ) e = 0 := by
  set G := C.gd xZ u with hG
  have hsum : G.F1 + G.F2 + G.F3 = 0 := by
    have := hg _ (List.get_mem C.gs u)
    simp only [Gate.holds] at this
    rw [← qz_cast, ← qz_cast, ← qz_cast] at this
    have h' : ((qz (C.gs.get u).f1 (xZ (C.gs.get u).i1) + qz (C.gs.get u).f2 (xZ (C.gs.get u).i2) +
        qz (C.gs.get u).f3 (xZ (C.gs.get u).i3) : ℤ) : ℚ) = 0 := by push_cast; exact this
    exact_mod_cast h'
  obtain ⟨i1, i2, i3⟩ := G.interp hsum
  have hDd := C.Dd_eq xZ u
  rw [← hG] at hDd
  have hN : G.N ≠ 0 := by
    intro h; rw [h, zero_mul] at hDd; exact C.Dd_ne hDd
  have hK : C.Kg xZ u ≠ 0 := by
    intro h; rw [h, mul_zero] at hDd; exact C.Dd_ne hDd
  obtain ⟨m1, m2, m3⟩ := C.gd_mem xZ u
  have hjR : C.opl u ∉ C.R := by rw [C.mem_R]; unfold opl; omega
  have hjJ := C.opl_mem u
  -- the generic slot
  have slot : ∀ (w : ℕ) (hw : w ∈ C.R) (x : ℤ) (hx : C.xW xZ w = x) (f : Quad) (F lam : ℤ)
      (hF : qz f x = F) (hint : lam * (G.Pm * mh w + G.Pn) = F * G.N),
      (mkT (mh w + mh (C.opl u)) (bb w (C.opl u)) f (C.Kp w (C.opl u)) lam
        (C.Kq w (C.opl u))).val (C.pF xZ) (C.qF xZ) e = 0 := by
    intro w hw x hx f F lam hF hint
    have hwJ : w ∉ C.J := by rw [C.mem_J]; rw [C.mem_R] at hw; omega
    rw [mkT_val _ _ _ _ _ _ (C.Kp_ne _ _ hjR), pt_ipt]
    have hBs := C.Bs_ne
    have hom := C.om_ne w
    have hpi := C.pi_ne w (C.opl u) hjR
    have hps := C.ps_ne (C.opl u)
    have hps' := C.ps'_ne w (C.opl u) hwJ
    have hm1 : (mh w : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (mh_pos _)
    have hm2 : (mh (C.opl u) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (mh_pos _)
    have hNq : (G.N : ℚ) ≠ 0 := by exact_mod_cast hN
    have hKq : (C.Kg xZ u : ℚ) ≠ 0 := by exact_mod_cast hK
    have e1 : ((eval (ipt w (C.opl u)) (C.pF xZ) : ℤ) : ℚ) / C.Kp w (C.opl u) = x := by
      rw [C.pF_eval xZ w _ hw, hx]
      unfold Kp; push_cast; field_simp
    have e2 : ((eval (ipt w (C.opl u)) (C.qF xZ) : ℤ) : ℚ) / C.Kq w (C.opl u) =
        (G.Pm * mh w + G.Pn : ℤ) / (G.N : ℚ) := by
      rw [C.qF_eval xZ w u, Finset.prod_mul_distrib]
      have hq' : C.Kq w (C.opl u) = (C.Lc * G.N * C.Kg xZ u * mh w * mh (C.opl u) *
          C.ps (C.opl u) * C.ps' w (C.opl u) : ℤ) := by
        unfold Kq Bs; rw [hDd]; push_cast; ring
      rw [hq']
      have hLc : (C.Lc : ℚ) ≠ 0 := by exact_mod_cast C.Lc_ne
      have : ((C.Lc * G.N * C.Kg xZ u * mh w * mh (C.opl u) * C.ps (C.opl u) *
          C.ps' w (C.opl u) : ℤ) : ℚ) ≠ 0 := by
        push_cast; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero hLc hNq) hKq) hm1) hm2) (by exact_mod_cast hps)) (by exact_mod_cast hps')
      rw [div_eq_div_iff this hNq]
      unfold ps ps'
      push_cast
      ring
    rw [e1, e2, ← qz_cast, hF]
    have hint' : (lam : ℚ) * (G.Pm * mh w + G.Pn) = F * G.N := by exact_mod_cast hint
    push_cast
    field_simp
    linarith
  intro τ hτ
  simp only [gTests, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl | rfl
  · have := slot _ m1 _ (by simp [xW, G, gd]) _ G.F1 _ rfl i1
    convert this using 3 <;> simp [G, gd, GD.l1]
  · have := slot _ m2 _ (by simp [xW, G, gd]) _ G.F2 _ rfl i2
    convert this using 3 <;> simp [G, gd, GD.l2]
  · have := slot _ m3 _ (by simp [xW, G, gd]) _ G.F3 _ rfl i3
    convert this using 3 <;> simp [G, gd, GD.l3]

end

end LCfg

end SurfaceCore

-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.AffineChart.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 c7f1b661bfc37fae7b18ab2a829024615d0b8e638d8a4b9ff930fa972fbe9510.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.ModelExtend

namespace V4UMPA
noncomputable section
open MvPolynomial

/-- Invertible affine-linear coordinate change `ψ : M[Bool × Fin n × Fin n] ≃ₐ[M] M[Bool × Fin (n*n)]`
defined by `X (bl, i, j) ↦ C (c1_mat i j) + ∑ a, C (e a i j) * X (bl, a)`,
so `0 ↦ (c1_mat, c1_mat)` (taking `c1_mat = 1` maps `0 ↦ (1, 1)`). -/
def affineChartHom {M : Type} [CommRing M] {n : ℕ}
    (e : Fin (n * n) → Matrix (Fin n) (Fin n) M)
    (c1_mat : Matrix (Fin n) (Fin n) M) :
    MvPolynomial (Bool × Fin n × Fin n) M →ₐ[M] MvPolynomial (Bool × Fin (n * n)) M :=
  MvPolynomial.aeval fun z : Bool × Fin n × Fin n =>
    C (c1_mat z.2.1 z.2.2) + ∑ a : Fin (n * n), C (e a z.2.1 z.2.2) * X (z.1, a)

def affineChartInv {M : Type} [CommRing M] {n : ℕ}
    (invE : Fin n → Fin n → Fin (n * n) → M)
    (c1_mat : Matrix (Fin n) (Fin n) M) :
    MvPolynomial (Bool × Fin (n * n)) M →ₐ[M] MvPolynomial (Bool × Fin n × Fin n) M :=
  MvPolynomial.aeval fun z : Bool × Fin (n * n) =>
    ∑ i : Fin n, ∑ j : Fin n, C (invE i j z.2) * (X (z.1, i, j) - C (c1_mat i j))

lemma affineChart_left_inv {M : Type} [CommRing M] {n : ℕ}
    (e : Fin (n * n) → Matrix (Fin n) (Fin n) M)
    (invE : Fin n → Fin n → Fin (n * n) → M)
    (c1_mat : Matrix (Fin n) (Fin n) M)
    (hrecon : ∀ (u v i j : Fin n),
      ∑ a : Fin (n * n), invE u v a * e a i j = if u = i ∧ v = j then 1 else 0)
    (p : MvPolynomial (Bool × Fin n × Fin n) M) :
    affineChartInv invE c1_mat (affineChartHom e c1_mat p) = p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [affineChartHom, affineChartInv]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a z ha =>
    rw [map_mul, map_mul, ha]; congr 1
    rcases z with ⟨bl, i, j⟩
    simp only [affineChartHom, aeval_X, map_add, aeval_C, map_sum, map_mul, affineChartInv]
    have hsum : ∑ a : Fin (n * n), C (e a i j) *
        ∑ u : Fin n, ∑ v : Fin n, C (invE u v a) * (X (bl, u, v) - C (c1_mat u v)) =
        X (bl, i, j) - C (c1_mat i j) := by
      calc ∑ a, C (e a i j) * ∑ u, ∑ v, C (invE u v a) * (X (bl, u, v) - C (c1_mat u v))
          = ∑ u, ∑ v, C (∑ a, invE u v a * e a i j) * (X (bl, u, v) - C (c1_mat u v)) := by
              simp_rw [Finset.mul_sum]
              calc ∑ a, ∑ u, ∑ v, C (e a i j) * (C (invE u v a) * (X (bl, u, v) - C (c1_mat u v)))
                  = ∑ u, ∑ a, ∑ v, _ := Finset.sum_comm
                _ = ∑ u, ∑ v, ∑ a, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ u, ∑ v, C (∑ a, invE u v a * e a i j) * (X (bl, u, v) - C (c1_mat u v)) :=
                      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                        rw [map_sum, Finset.sum_mul]
                        exact Finset.sum_congr rfl fun a _ => by rw [map_mul]; ring
        _ = ∑ u, ∑ v, C (if u = i ∧ v = j then (1 : M) else 0) * (X (bl, u, v) - C (c1_mat u v)) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hrecon u v i j]
        _ = X (bl, i, j) - C (c1_mat i j) := by
              rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single j]
                · simp
                · intro v _ hne; simp [hne]
                · intro h; exact (h (Finset.mem_univ j)).elim
              · intro u _ hne; exact Finset.sum_eq_zero fun v _ => by simp [hne]
              · intro h; exact (h (Finset.mem_univ i)).elim
    change C (c1_mat i j) + ∑ a : Fin (n * n), C (e a i j) *
      ∑ u : Fin n, ∑ v : Fin n, C (invE u v a) * (X (bl, u, v) - C (c1_mat u v)) = X (bl, i, j)
    rw [hsum]; ring

lemma affineChart_right_inv_single {M : Type} [CommRing M] {n : ℕ}
    (e : Fin (n * n) → Matrix (Fin n) (Fin n) M)
    (invE : Fin n → Fin n → Fin (n * n) → M)
    (c1_mat : Matrix (Fin n) (Fin n) M)
    (hdual : ∀ a b : Fin (n * n),
      ∑ i : Fin n, ∑ j : Fin n, invE i j a * e b i j = if a = b then 1 else 0)
    (bl : Bool) (a : Fin (n * n)) :
    affineChartHom e c1_mat (affineChartInv invE c1_mat (X (bl, a))) = X (bl, a) := by
  rw [affineChartInv, aeval_X, map_sum]
  have hterm : ∀ i : Fin n, affineChartHom e c1_mat (∑ j : Fin n, C (invE i j a) * (X (bl, i, j) - C (c1_mat i j))) =
      ∑ j : Fin n, C (invE i j a) * ∑ b : Fin (n * n), C (e b i j) * X (bl, b) := fun i => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_sub]
    rw [show affineChartHom e c1_mat (C (invE i j a)) = C (invE i j a) from aeval_C _ _,
      show affineChartHom e c1_mat (C (c1_mat i j)) = C (c1_mat i j) from aeval_C _ _,
      show affineChartHom e c1_mat (X (bl, i, j)) =
        C (c1_mat i j) + ∑ b : Fin (n * n), C (e b i j) * X (bl, b) from aeval_X _ _, add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  calc ∑ i : Fin n, ∑ j : Fin n, C (invE i j a) * ∑ b : Fin (n * n), C (e b i j) * X (bl, b)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin (n * n), C (invE i j a * e b i j) * X (bl, b) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_mul, mul_assoc]
    _ = ∑ i : Fin n, ∑ b : Fin (n * n), ∑ j : Fin n, C (invE i j a * e b i j) * X (bl, b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b : Fin (n * n), ∑ i : Fin n, ∑ j : Fin n, C (invE i j a * e b i j) * X (bl, b) :=
          Finset.sum_comm
    _ = ∑ b : Fin (n * n), C (∑ i : Fin n, ∑ j : Fin n, invE i j a * e b i j) * X (bl, b) :=
          Finset.sum_congr rfl fun b _ => by
            simp_rw [map_sum, Finset.sum_mul]
    _ = ∑ b : Fin (n * n), C (if a = b then (1 : M) else 0) * X (bl, b) :=
          Finset.sum_congr rfl fun b _ => by rw [hdual a b]
    _ = X (bl, a) := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_univ a)).elim

lemma affineChart_right_inv {M : Type} [CommRing M] {n : ℕ}
    (e : Fin (n * n) → Matrix (Fin n) (Fin n) M)
    (invE : Fin n → Fin n → Fin (n * n) → M)
    (c1_mat : Matrix (Fin n) (Fin n) M)
    (hdual : ∀ a b : Fin (n * n),
      ∑ i : Fin n, ∑ j : Fin n, invE i j a * e b i j = if a = b then 1 else 0)
    (p : MvPolynomial (Bool × Fin (n * n)) M) :
    affineChartHom e c1_mat (affineChartInv invE c1_mat p) = p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [affineChartHom, affineChartInv]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a z ha =>
    rcases z with ⟨bl, b⟩
    rw [map_mul, map_mul, ha, affineChart_right_inv_single e invE c1_mat hdual bl b]

/-- Evaluation formula for `affineChartHom`. -/
lemma eval₂_affineChartHom {M R : Type} [CommRing M] [CommRing R] {n : ℕ}
    (φ : M →+* R)
    (e : Fin (n * n) → Matrix (Fin n) (Fin n) M)
    (c1_mat : Matrix (Fin n) (Fin n) M)
    (u : Bool × Fin (n * n) → R)
    (p : MvPolynomial (Bool × Fin n × Fin n) M) :
    eval₂ φ u (affineChartHom e c1_mat p) =
      eval₂ φ (fun z : Bool × Fin n × Fin n =>
        φ (c1_mat z.2.1 z.2.2) + ∑ a : Fin (n * n), φ (e a z.2.1 z.2.2) * u (z.1, a)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [affineChartHom]
  | add a b ha hb => rw [map_add, eval₂_add, eval₂_add, ha, hb]
  | mul_X a z ha =>
    rw [map_mul, eval₂_mul, eval₂_mul, ha]; congr 1
    rcases z with ⟨bl, i, j⟩
    simp only [affineChartHom, aeval_X, eval₂_X]
    change eval₂Hom φ u (C (c1_mat i j) + ∑ a, C (e a i j) * X (bl, a)) = _
    simp only [map_add, map_sum, map_mul, coe_eval₂Hom, eval₂_C, eval₂_X]

/-- Commutation of `affineChartHom` with coefficient extension `MvPolynomial.map φ`. -/
lemma map_affineChartHom {M R : Type} [CommRing M] [CommRing R] {n : ℕ}
    (φ : M →+* R)
    (e : Fin (n * n) → Matrix (Fin n) (Fin n) M)
    (c1_mat : Matrix (Fin n) (Fin n) M)
    (p : MvPolynomial (Bool × Fin n × Fin n) M) :
    MvPolynomial.map φ (affineChartHom e c1_mat p) =
      affineChartHom (fun a => (e a).map φ) (c1_mat.map φ) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [affineChartHom]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a z ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
    rcases z with ⟨bl, i, j⟩
    simp [affineChartHom]

/-- Chain rule: if `g : Fin c' → M[Z n]` has Jacobian at `x₀ = c1_mat` of full row rank `c'`,
then `g' i := affineChartHom e c1_mat (g i)` has Jacobian at `0` of full row rank `c'`! -/
lemma full_row_rank_affineChart {M : Type} [Field M] {n c' : ℕ}
    (e : Fin (n * n) → Matrix (Fin n) (Fin n) M)
    (invE : Fin n → Fin n → Fin (n * n) → M)
    (c1_mat : Matrix (Fin n) (Fin n) M)
    (hrecon : ∀ (u v i j : Fin n),
      ∑ a : Fin (n * n), invE u v a * e a i j = if u = i ∧ v = j then 1 else 0)
    (g : Fin c' → MvPolynomial (Bool × Fin n × Fin n) M)
    (cols : Fin c' ↪ Bool × Fin n × Fin n)
    (hdet : eval (fun z : Bool × Fin n × Fin n => c1_mat z.2.1 z.2.2)
      (Matrix.of fun i j : Fin c' => pderiv (cols j) (g i)).det ≠ 0) :
    LinearIndependent M (fun i : Fin c' => fun w : Bool × Fin (n * n) =>
      eval (0 : Bool × Fin (n * n) → M) (pderiv w (affineChartHom e c1_mat (g i)))) := by
  have hchain : ∀ (p : MvPolynomial (Bool × Fin n × Fin n) M) (bl : Bool) (a : Fin (n * n)),
      eval (0 : Bool × Fin (n * n) → M) (pderiv (bl, a) (affineChartHom e c1_mat p)) =
      ∑ i : Fin n, ∑ j : Fin n,
        eval (fun z : Bool × Fin n × Fin n => c1_mat z.2.1 z.2.2) (pderiv (bl, i, j) p) *
          e a i j := by
    intro p bl a
    induction p using MvPolynomial.induction_on with
    | C r => simp [affineChartHom]
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_add, add_mul]
    | mul_X p₁ z h₁ =>
      have h0_ev : ∀ q, eval (0 : Bool × Fin (n * n) → M) (affineChartHom e c1_mat q) =
          eval (fun z : Bool × Fin n × Fin n => c1_mat z.2.1 z.2.2) q := fun q => by
        have h := eval₂_affineChartHom (RingHom.id M) e c1_mat 0 q
        simpa only [eval₂_id, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
          RingHom.id_apply] using h
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        h₁, h0_ev p₁, h0_ev (X z)]
      have hsum_split : ∑ i : Fin n, ∑ j : Fin n,
          eval (fun y => c1_mat y.2.1 y.2.2) (pderiv (bl, i, j) (p₁ * X z)) * e a i j =
          (∑ i : Fin n, ∑ j : Fin n,
            eval (fun y => c1_mat y.2.1 y.2.2) (pderiv (bl, i, j) p₁) * e a i j) *
            c1_mat z.2.1 z.2.2 +
          eval (fun y => c1_mat y.2.1 y.2.2) p₁ *
            (∑ i : Fin n, ∑ j : Fin n,
              eval (fun y => c1_mat y.2.1 y.2.2) (pderiv (bl, i, j) (X z)) * e a i j) := by
        calc ∑ i, ∑ j, eval _ (pderiv (bl, i, j) (p₁ * X z)) * e a i j
            = ∑ i, ∑ j, (eval _ (pderiv (bl, i, j) p₁) * e a i j * c1_mat z.2.1 z.2.2 +
                eval _ p₁ * (eval _ (pderiv (bl, i, j) (X z)) * e a i j)) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
                    eval_X]; ring
          _ = _ := by
                simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hLR : eval (0 : Bool × Fin (n * n) → M) (pderiv (bl, a) (affineChartHom e c1_mat (X z))) =
          ∑ i : Fin n, ∑ j : Fin n,
            eval (fun y => c1_mat y.2.1 y.2.2) (pderiv (bl, i, j) (X z)) * e a i j := by
        rcases z with ⟨bl', u, v⟩
        have hhom_X : affineChartHom e c1_mat (X (bl', u, v)) =
            C (c1_mat u v) + ∑ b : Fin (n * n), C (e b u v) * X (bl', b) :=
          aeval_X _ (bl', u, v)
        rw [hhom_X, map_add, pderiv_C, zero_add, map_sum, map_sum]
        have hL : ∑ b : Fin (n * n), eval (0 : Bool × Fin (n * n) → M)
            (pderiv (bl, a) (C (e b u v) * X (bl', b))) =
            if bl = bl' then e a u v else 0 := by
          rw [Finset.sum_eq_single a]
          · rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X, map_mul, eval_C]
            by_cases hb : bl = bl'
            · subst hb; simp
            · have hne : (bl', a) ≠ (bl, a) := fun h => hb (congrArg Prod.fst h).symm
              simp [hb, hne]
          · intro b _ hne
            rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X, map_mul, eval_C]
            have hne' : (bl', b) ≠ (bl, a) := fun h => hne (congrArg Prod.snd h)
            simp [hne']
          · intro h; exact (h (Finset.mem_univ a)).elim
        have hR : ∑ i : Fin n, ∑ j : Fin n,
            eval (fun y => c1_mat y.2.1 y.2.2) (pderiv (bl, i, j) (X (bl', u, v))) * e a i j =
            if bl = bl' then e a u v else 0 := by
          by_cases hb : bl = bl'
          · subst hb
            rw [if_pos rfl, Finset.sum_eq_single u]
            · rw [Finset.sum_eq_single v]
              · simp [pderiv_X]
              · intro j _ hne; simp [pderiv_X, hne.symm]
              · intro h; exact (h (Finset.mem_univ v)).elim
            · intro i _ hne
              exact Finset.sum_eq_zero fun j _ => by simp [pderiv_X, hne.symm]
            · intro h; exact (h (Finset.mem_univ u)).elim
          · rw [if_neg hb]
            exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
              have hne' : (bl', u, v) ≠ (bl, i, j) := fun h => hb (congrArg Prod.fst h).symm
              simp [pderiv_X, hne']
        rw [hL, hR]
      rw [hsum_split, eval_X, hLR]; ring
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have hv_orig : ∀ (bl : Bool) (u v' : Fin n),
      ∑ k : Fin c', v k * eval (fun y => c1_mat y.2.1 y.2.2) (pderiv (bl, u, v') (g k)) = 0 := by
    intro bl u v'
    calc ∑ k : Fin c', v k * eval (fun y => c1_mat y.2.1 y.2.2) (pderiv (bl, u, v') (g k))
        = ∑ i : Fin n, ∑ j : Fin n, (∑ a : Fin (n * n), invE u v' a * e a i j) *
            ∑ k : Fin c', v k * eval (fun y => c1_mat y.2.1 y.2.2) (pderiv (bl, i, j) (g k)) := by
            simp_rw [hrecon u v']
            rw [Finset.sum_eq_single u]
            · rw [Finset.sum_eq_single v']
              · simp
              · intro j _ hne; simp [hne.symm]
              · intro h; exact (h (Finset.mem_univ v')).elim
            · intro i _ hne; exact Finset.sum_eq_zero fun j _ => by simp [hne.symm]
            · intro h; exact (h (Finset.mem_univ u)).elim
      _ = ∑ a : Fin (n * n), invE u v' a *
            ∑ k : Fin c', v k * eval (0 : Bool × Fin (n * n) → M)
              (pderiv (bl, a) (affineChartHom e c1_mat (g k))) := by
            simp_rw [hchain]
            calc ∑ i, ∑ j, (∑ a, invE u v' a * e a i j) *
                    ∑ k, v k * eval _ (pderiv (bl, i, j) (g k))
                = ∑ a, ∑ k, ∑ i, ∑ j, invE u v' a * (v k * (eval _ (pderiv (bl, i, j) (g k)) * e a i j)) := by
                    simp_rw [Finset.sum_mul, Finset.mul_sum]
                    calc ∑ i, ∑ j, ∑ a, ∑ k, _
                        = ∑ i, ∑ a, ∑ j, ∑ k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                      _ = ∑ a, ∑ i, ∑ j, ∑ k, _ := Finset.sum_comm
                      _ = ∑ a, ∑ i, ∑ k, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                      _ = ∑ a, ∑ k, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
                            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
              _ = _ := Finset.sum_congr rfl fun a _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
                      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun a _ => by
            have ha := congrFun hv (bl, a)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
            rw [ha, mul_zero]
  let J : Matrix (Fin c') (Fin c') M :=
    Matrix.of fun k l => eval (fun y => c1_mat y.2.1 y.2.2) (pderiv (cols l) (g k))
  have hJT_u : IsUnit J.transpose.det := by
    rw [Matrix.det_transpose]
    refine isUnit_iff_ne_zero.mpr ?_
    have hm : J = (eval (fun y : Bool × Fin n × Fin n => c1_mat y.2.1 y.2.2)).mapMatrix
        (Matrix.of fun i j : Fin c' => pderiv (cols j) (g i)) := rfl
    rw [hm, ← RingHom.map_det]
    exact hdet
  have hmul0 : J.transpose.mulVec v = 0 := by
    funext l
    rcases hcl : cols l with ⟨bl, u, v'⟩
    change ∑ k : Fin c', J k l * v k = 0
    have heq : ∑ k : Fin c', J k l * v k =
        ∑ k : Fin c', v k * eval (fun y => c1_mat y.2.1 y.2.2) (pderiv (bl, u, v') (g k)) :=
      Finset.sum_congr rfl fun k _ => by
        change eval (fun y => c1_mat y.2.1 y.2.2) (pderiv (cols l) (g k)) * v k = _
        rw [hcl, mul_comm]
    exact heq.trans (hv_orig bl u v')
  have hv0 : v = 0 := by
    have := congrArg (J.transpose⁻¹).mulVec hmul0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J.transpose hJT_u, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  intro k; exact congrFun hv0 k

end
end V4UMPA

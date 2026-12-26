import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Centers
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.WordsMain

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceCore.LCfg
open MvPolynomial Matrix
-- Kernel padding as in SurfaceCore.LiftHyp.long_words_of, before specializing the matrices.
theorem pad (w : List (Fin 3)) (m N : ℕ) : ∃ v : List (Fin 3), Reduced v ∧ N ≤ v.length ∧
    mlow m (wmat v - wmat w) := by
  let σ := red w
  have hσr : Reduced σ := (reduced_iff_chain _).mpr (red_chain _)
  obtain ⟨u, hu, hne, hum⟩ := exists_kernel m
  obtain ⟨h, hh, hh1, hh2, hhm⟩ := ends_one u hu hne hum
  obtain ⟨i, j, hij, hi1, hj1, hiσ⟩ : ∃ i j : Fin 3, i ≠ j ∧ i ≠ 1 ∧ j ≠ 1 ∧
      ∀ x ∈ σ.head?, x ≠ i := by
    by_cases hσ0 : σ.head? = some 0
    · refine ⟨2, 0, by decide, by decide, by decide, fun x hx => ?_⟩
      rw [hσ0] at hx; simp at hx; subst hx; decide
    · refine ⟨0, 2, by decide, by decide, by decide, fun x hx hxi => ?_⟩
      subst hxi; exact hσ0 hx
  set g := alt i j (N + 1) with hg
  have hgc := alt_chain hij (N + 1)
  have hgne : g ≠ [] := by simp [hg, alt]
  have hhne : h ≠ [] := by intro h0; rw [h0] at hh1; simp at hh1
  set v := g ++ h ++ g.reverse with hv
  have hvm : mlow m (wmat v - 1) := by
    rw [hv, wmat_append, wmat_append]
    exact mlow_conj (wmat_mul_reverse g) hhm
  refine ⟨v ++ σ, ?_, ?_, ?_⟩
  · rw [reduced_iff_chain]
    have c1 : List.IsChain (· ≠ ·) (g ++ h) := by
      refine List.IsChain.append hgc hh (fun x hx y hy => ?_)
      rw [alt_last i j (N + 1) x hx]
      rw [hh1] at hy; simp at hy; subst hy; exact hj1
    have hlast : (g ++ h).getLast? = some 1 := by
      rw [List.getLast?_append, hh2]; rfl
    have c2 : List.IsChain (· ≠ ·) v := by
      refine List.IsChain.append c1 ?_ (fun x hx y hy => ?_)
      · exact List.isChain_reverse.mpr (hgc.imp (fun a b hab => Ne.symm hab))
      · rw [hlast] at hx; simp at hx; subst hx
        rw [List.head?_reverse] at hy
        rw [alt_last i j (N + 1) y hy]; exact Ne.symm hj1
    have hvlast : ∀ x ∈ v.getLast?, x = i := by
      intro x hx
      rw [hv, List.getLast?_append, List.getLast?_reverse] at hx
      have hgh : ∃ z, g.head? = some z := by
        cases hgg : g with
        | nil => exact absurd hgg hgne
        | cons a _ => exact ⟨a, rfl⟩
      obtain ⟨z, hz⟩ := hgh
      rw [hz] at hx
      simp at hx; subst hx
      exact alt_head i j (N + 1) _ hz
    refine List.IsChain.append c2 ((reduced_iff_chain σ).mp hσr) (fun x hx y hy => ?_)
    rw [hvlast x hx]
    exact Ne.symm (hiσ y hy)
  · simp [hv, hg, alt_length]; omega
  · have h := mlow_mul hvm (mlow_zero_left (wmat σ))
    rw [sub_mul,one_mul, Nat.add_zero, ← wmat_append,show wmat σ = wmat w from wmat_red w] at h
    exact h

def Entries (d : ℕ) (w : List (Fin 3)) (p p' q q' : P3) : Prop :=
  homogeneousComponent (2*d+2) (wmat w 0 2) = X 0 * X 2 * SurfaceCore.sq p ∧
  homogeneousComponent (2*d+2) (wmat w 1 2) = X 1 * X 2 * SurfaceCore.sq p' ∧
  homogeneousComponent (2*d+3) (wmat w 1 2) = X 0 * SurfaceCore.sq q ∧
  homogeneousComponent (2*d+3) (wmat w 0 2) = X 1 * SurfaceCore.sq q'

lemma padded {d : ℕ} {w : List (Fin 3)} {p p' q q' : P3} (N : ℕ)
    (hm : mlow (2*d+2) (wmat w - 1)) (h : Entries d w p p' q q') :
    ∃ v, Reduced v ∧ N ≤ v.length ∧ mlow (2*d+2) (wmat v - 1) ∧ Entries d v p p' q q' := by
  obtain ⟨v,hv,hl,hh⟩ := pad w (2*d+4) N
  have hb := mlow_add (mlow_mono (by omega : 2*d+2 ≤ 2*d+4) hh) hm
  rw [sub_add_sub_cancel] at hb
  have he (a : Fin 3) (n : ℕ) (hn : n < 2*d+4) :
      homogeneousComponent n (wmat v a 2) = homogeneousComponent n (wmat w a 2) := by
    have := hc_of_low (hh a 2) hn
    rw [Matrix.sub_apply,map_sub,sub_eq_zero] at this
    exact this
  refine ⟨v,hv,hl,hb,?_⟩
  unfold Entries
  rw [he 0 _ (by omega),he 1 _ (by omega),he 1 _ (by omega),he 0 _ (by omega)]
  exact h

theorem posTrials (C : LCfg) : ∀ τ ∈ trials C 1, 0 < τ.r := by
  intro τ hτ
  simp only [trials, List.mem_append, List.mem_singleton] at hτ
  rcases hτ with (((h | h) | h) | h) | rfl
  · simp only [tP, List.mem_map] at h
    obtain ⟨p, -, rfl⟩ := h
    exact add_pos (mh_pos _) (mh_pos _)
  · obtain ⟨j,-,hj⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> exact mul_pos (by norm_num) (mh_pos j)
  · simp only [tQ, List.mem_map] at h
    obtain ⟨p, -, rfl⟩ := h
    exact add_pos (mh_pos _) (mh_pos _)
  · simp only [List.mem_flatMap] at h
    obtain ⟨u, -, hu⟩ := h
    simp only [gates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;>
      (unfold mkT; split_ifs <;> exact add_pos (mh_pos _) (mh_pos _))
  · exact add_pos (mh_pos _) (mh_pos _)


structure Circuit (W : ℕ → Prop) (d : ℕ) (ts : List Test) : Prop where
  hd : 1 ≤ d
  ne : ts ≠ []
  pos : ∀ τ ∈ ts, 0 < τ.r
  reg : ∀ τ ∈ ts, Regular τ
  read : ∀ r : ℤ, r ≠ 0 → ∀ (e : ℕ) (p q : P3), p.IsHomogeneous d → q.IsHomogeneous (d+2) →
    (∀ τ ∈ ts, (adj r τ).val p q e = 0) → W e
  write : ∀ r : ℤ, r ≠ 0 → ∀ e, W e → ∀ N : ℕ, ∃ (w : List (Fin 3)) (p q q' : P3),
    Reduced w ∧ N ≤ w.length ∧ mlow (2*d+2) (wmat w - 1) ∧
    Entries d w p (C r * p) q q' ∧ ∀ τ ∈ ts, (adj r τ).val p (sharp r q q') e = 0

-- Chain length and denominator argument of SurfaceCore.lines.
theorem circuit (W : ℕ → Prop) (hW : REPred W) : ∃ d ts, Circuit W d ts := by
  obtain ⟨m0, A, hc⟩ := circuit_re W hW
  obtain ⟨s, hs⟩ := exists_chain_len A m0
  obtain ⟨n, gs, pin, hn, hg, hdist, hcomp, hsound⟩ := hc s
  let C : LCfg := ⟨n, gs, pin, A + m0 * s + 1, by omega, by omega, by omega, hdist⟩
  refine ⟨C.d, trials C 1, C.hd,List.ne_nil_of_mem (a := C.tPin) (by simp [trials]),posTrials C,regular C, ?_, ?_⟩
  · intro r hr e p q hp hq hT
    obtain ⟨x, hgx, hpx, hint⟩ := sound C r hr e p q hp hq ((adj_trials C r hr p q e).mpr hT)
    set M0 : ℤ := C.Bs * ∏ i ∈ C.R, C.om i
    have hM0 : M0 ≠ 0 := mul_ne_zero C.Bs_ne
      (Finset.prod_ne_zero_iff.mpr (fun i _ => C.om_ne i))
    refine hsound e x M0.natAbs (Int.natAbs_pos.mpr hM0) ?_ (fun w => ?_) hgx hpx
    · have hb := C.bound
      have : 9 * (C.d + 1) ^ 3 < 2 ^ s := by
        have : C.d + 1 = A + m0 * s + 2 := rfl
        rw [this]; exact hs
      exact lt_of_le_of_lt hb (Nat.pow_lt_pow_right (by norm_num) this)
    · obtain ⟨z, hz⟩ := hint w
      have hab : ((M0.natAbs : ℕ) : ℚ) = |(M0 : ℚ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; norm_cast; simp
      rcases abs_choice (M0 : ℚ) with h | h
      · exact ⟨z, by rw [hab, h]; exact hz⟩
      · exact ⟨-z, by rw [hab, h]; push_cast; linarith⟩
  · intro r hr e he N
    obtain ⟨xZ, hgx, hpx⟩ := hcomp e he

    have hm (p : P3) (i : ℕ) (hp : p.IsHomogeneous i) : (MvPolynomial.C r * p).IsHomogeneous i :=
      by simpa using (isHomogeneous_C (Fin 3) r).mul hp
    have hd (p : P3) (hp : ∀ s, C.Lc ∣ p.coeff s) (s) :
        C.Lc ∣ (MvPolynomial.C r * p).coeff s := by
      rw [coeff_C_mul];exact dvd_mul_of_dvd_right (hp _) _
    obtain ⟨w,hw,hw'⟩ := realize C.d (C.pF xZ) (MvPolynomial.C r * C.pF xZ)
      (MvPolynomial.C r * form C xZ side) (form C xZ altSide)
      (C.pF_homog xZ) (hm _ _ (C.pF_homog xZ)) (hm _ _ (formHom C xZ side sideHom))
      (formHom C xZ altSide altHom) (C.pF_dvd xZ) (hd _ (C.pF_dvd xZ))
      (hd _ (formDvd C xZ side)) (formDvd C xZ altSide)
      (by rw [coeff_C_mul,side0,mul_zero]) (alt0 C xZ)
    obtain ⟨v,hv,hl,hv1,hv2⟩ := padded N hw hw'
    refine ⟨v,_,_,_,hv,hl,hv1,hv2,?_⟩
    exact (adj_trials C r hr _ _ e).mp (complete C r hr e xZ hgx hpx)

end
end SFP

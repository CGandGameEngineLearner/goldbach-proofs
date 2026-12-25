import Mathlib
open Finset
theorem Conjectures.Goldbach.RoughEvenPairOrientationAndCyclicNorm : (by
  classical
  exact
    (∀ (N : ℕ) (E : Fin N → Fin N → ℕ),
      2 ≤ N → Even N → (∀ i : Fin N, E i i = 0) →
      (∀ i j : Fin N, i ≠ j → E i j + E j i = 1) →
      let c : Fin N → ℕ := fun i => ∑ j : Fin N, E i j;
      (∀ i : Fin N, c i ≤ N - 1) ∧
      2 * (∑ i : Fin N, c i) = N * (N - 1) ∧
      (∃ i j : Fin N, c i ≠ c j) ∧
      (∀ p : ℕ, Nat.Prime p → N < p → ∃ i j : Fin N, (c i : ZMod p) ≠ (c j : ZMod p))) ∧
    (∀ (E L : Type) [Ring E] [CommRing L] (ι : L →+* E) (ρ : L ≃+* L)
      (V e : E) (h : L) (q : ℕ),
      (∀ a : L, V * ι a = ι (ρ a) * V) → V * e = ι h * e →
      V ^ q * e = ι (∏ j ∈ Finset.range q, (ρ^[j]) h) * e) ∧
    (∀ (E : Type) [Ring E] (e : E), e * e = e →
      (∀ x : E, x * e = x ↔ ∃ y : E, x = y * e) ∧
      (∀ (L : Type) [Field L] (f : L →+* E), e ≠ 0 → Function.Injective (fun a : L => f a * e))) ∧
    (∀ (q : ℕ) (ξ : ℂ), Nat.Prime q → IsPrimitiveRoot ξ q →
      (∏ a ∈ Finset.Icc 1 (q - 1), (1 - ξ ^ a)) = (q : ℂ))) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro N E hN he hd hpair
    dsimp only
    let c (i:Fin N):ℕ:=∑ j:Fin N,E i j
    have hrow (i:Fin N) : c i≤N-1 := by
      calc
        c i ≤ ∑ j:Fin N,if j=i then 0 else 1 := by
          apply sum_le_sum
          intro j hj
          by_cases H:j=i
          · subst j;simp [hd]
          · have HH:=hpair i j (Ne.symm H)
            simp [H];omega
        _=N-1 := by simp [sum_ite,Finset.filter_ne',Fintype.card_fin,card_erase_of_mem]
    have hs : 2*(∑ i:Fin N,c i)=N*(N-1) := by
      have A : (∑ i:Fin N,c i)+(∑ i:Fin N,c i)=
          ∑ i:Fin N,∑ j:Fin N,(E i j+E j i) := by
        dsimp [c]
        nth_rw 2 [sum_comm]
        simp_rw [←sum_add_distrib]
      rw [←two_mul] at A
      rw [A]
      have HL (i:Fin N) : (∑ j:Fin N,(E i j+E j i))=N-1 := by
        calc
          _=∑ j:Fin N,if j=i then 0 else 1 := by
            apply sum_congr rfl
            intro j hj
            by_cases H:j=i
            · subst j;simp [hd]
            · simp [H,hpair i j (Ne.symm H)]
          _=N-1:=by simp [sum_ite,Finset.filter_ne',Fintype.card_fin,card_erase_of_mem]
      simp [HL]
    have hne : ∃ i j:Fin N,c i≠c j := by
      by_contra! H
      let i0:Fin N:=⟨0,by omega⟩
      have HH : (∑ i:Fin N,c i)=N*c i0 := by
        rw [sum_congr rfl (fun i _=>H i i0)]
        simp
      rw [HH,show 2*(N*c i0)=N*(2*c i0) by ring] at hs
      have H2 := Nat.eq_of_mul_eq_mul_left (show 0<N by omega) hs
      obtain ⟨k,hk⟩:=he
      omega
    refine ⟨hrow,hs,hne,?_⟩
    intro p hp hNp
    obtain ⟨i,j,hij⟩:=hne
    refine ⟨i,j,?_⟩
    intro H
    have Hm: c i % p=c j % p := (ZMod.natCast_eq_natCast_iff ..).mp H
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (hrow i) (by omega)),Nat.mod_eq_of_lt (lt_of_le_of_lt (hrow j) (by omega))] at Hm
    exact hij Hm
  · intro E L _ _ ι ρ V e h q hrel he
    have commute (n:ℕ) (a:L) : V^n*ι a=ι ((ρ^[n]) a)*V^n := by
      induction n generalizing a with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,mul_assoc,hrel,←mul_assoc,ih]
        rw [Function.iterate_succ_apply,mul_assoc]
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ,mul_assoc,he,←mul_assoc,commute,mul_assoc,ih,prod_range_succ,map_mul]
      rw [←mul_assoc,←map_mul,←map_mul,mul_comm ((ρ^[q]) h)]
  · intro E _ e he
    constructor
    · intro x
      constructor
      · intro h;exact ⟨x,h.symm⟩
      · rintro ⟨y,rfl⟩
        rw [mul_assoc,he]
    · intro L _ f hne a b H
      by_contra Hne
      have hs : a-b≠0 := sub_ne_zero.mpr Hne
      change f a*e=f b*e at H
      have Hz : f (a-b)*e=0 := by rw [map_sub,sub_mul,H,sub_self]
      have hh := congrArg (fun x:E=>f (a-b)⁻¹*x) Hz
      rw [←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul,mul_zero] at hh
      exact hne hh
  · intro q ξ hp hξ
    have H : q-1+1=q := by have :=hp.two_le;omega
    have hξ' : IsPrimitiveRoot ξ (q-1+1) := by rwa [H]
    have Z := hξ'.prod_one_sub_pow_eq_order
    have Hcast : ((q-1:ℕ):ℂ)+1=(q:ℂ) := by rw [Nat.cast_sub (by have:=hp.two_le;omega),Nat.cast_one];ring
    rw [Hcast] at Z
    rw [show Icc 1 (q-1)=Ico 1 q by ext i; simp; omega,prod_Ico_eq_prod_range]
    simpa [add_comm] using Z

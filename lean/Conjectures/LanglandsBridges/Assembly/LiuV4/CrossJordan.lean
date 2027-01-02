import Conjectures.LanglandsBridges.Assembly.LiuV4.CrossSatake
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.JordanMap
namespace LiuGlobalTransfer.Dual
open PinEquivariant AC FDJordan
set_option maxHeartbeats 5500000
-- Generalization of AC.groupPowers to two ambient groups.


theorem crossPowers {U V : Type} [Group U] [Group V] (G : Subgroup U) (H : Subgroup V) (f : G →* H) (P : U) (Q : V)
    (h : ∀ x : G, ∃ y : G, y.val = P*x.val*P⁻¹ ∧ (f y).val * Q = Q * (f x).val)
    (s : G) (m : ℕ) (hm : P^m = 1) :
    ∃ t : G, t.val = (s.val*P)^m ∧ ((f s).val*Q)^m = (f t).val * Q^m ∧
      ∀ x : G, Commute (f x).val (Q^m) := by
  have move (n : ℕ) (x : G) :
      ∃ y : G, P^n * x.val = y.val * P^n ∧ Q^n * (f x).val = (f y).val * Q^n := by
    induction n with
    | zero => exact ⟨x,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy,fy⟩ := ih
      obtain ⟨z,hz,fz⟩ := h y
      refine ⟨z,?_,?_⟩
      · rw [pow_succ',mul_assoc,hy,← mul_assoc,hz,mul_assoc (P * y.val),
          inv_mul_cancel_left]
      · rw [pow_succ',mul_assoc,fy,← mul_assoc,← fz,mul_assoc]
  have factor (n : ℕ) : ∃ t : G, (s.val*P)^n = t.val * P^n ∧
      ((f s).val*Q)^n = (f t).val * Q^n := by
    induction n with
    | zero => exact ⟨1,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨t,ht,ft⟩ := ih
      obtain ⟨y,hy,fy⟩ := move n s
      refine ⟨t*y,?_,?_⟩
      · rw [pow_succ,ht,Subgroup.coe_mul,pow_succ,mul_assoc t.val,
          ← mul_assoc (P ^ n),hy,mul_assoc y.val,mul_assoc t.val]
      · rw [pow_succ,ft,map_mul,Subgroup.coe_mul,pow_succ,mul_assoc (f t).val,
          ← mul_assoc (Q ^ n),fy,mul_assoc (f y).val,mul_assoc (f t).val]
  obtain ⟨t,ht,ft⟩ := factor m
  rw [hm,mul_one] at ht
  refine ⟨t,ht.symm,ft,?_⟩
  intro x
  obtain ⟨y,hy,fy⟩ := move m x
  rw [hm,one_mul,mul_one] at hy
  have eq : x = y := Subtype.ext hy
  subst y
  exact fy.symm

variable {k Γ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] {n m : ℕ}
  {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
  {σ : Γ →* Equiv.Perm (Fin n)} {τ : Γ →* Equiv.Perm (Fin m)}

omit [IsAlgClosed k] [CharZero k] in
theorem permActD (d : Γ →* Equiv.Perm (Fin n)) (g : Γ) (x : M k n) :
    (perm k d g).val * x * (perm k d g).inv = act (d g) x := by
  simpa only [map_inv,act] using AC.permAct d g x
omit [IsAlgClosed k] [CharZero k] in
theorem rangePowerD (d : Γ →* Equiv.Perm (Fin n)) (g : Γ) (x : (M k n)ˣ)
    (m : ℕ) (h : d (g ^ m) = 1) :
    ((List.range m).map fun i => act (d (g^i)) x.val).prod =
      ((x * perm k d g)^m).val := by
  simpa only [map_inv,act] using AC.rangePower d g x m h

-- Adapted from AC.jordanMap, with separate dimensions.
theorem pushJordan (hσ : Stable G σ) {W : Set Γ} (f : G →* H)
    (hf : RegularHom f) (a : Γ → H) (c : Compatible W σ τ f a)
    (g : Γ) (hg : g ∈ W) (ha : TwSS τ g (a g).val.val)
    (x u s : G) (hj : Jord σ g x u s) :
    Jord τ g (f x * a g) (f u) (f s * a g) := by
  classical
  have he := c g hg
  have hsemi (v : G) (hv : Module.End.IsSemisimple v.val.val.toLin') :
      Module.End.IsSemisimple (f v).val.val.toLin' := by
    exact (AC.diag_iff _).mp (regularPieces f hf v 1 (Commute.one_right _)
      ((AC.diag_iff _).mpr hv) (by
        change ((1 : M k n)-1)^n = 0
        cases n with
        | zero => exact Subsingleton.elim _ _
        | succ n => simp)).1
  have huni (v : G) (hv : (v.val.val-1)^n = 0) :=
    (regularPieces f hf 1 v (Commute.one_left _) ⟨1,fun i j hij => by simp [hij]⟩ hv).2
  obtain ⟨hu,hs,hc,hx⟩ := hj
  refine ⟨huni _ hu, ?_, ?_, by rw [hx,map_mul,mul_assoc]⟩
  · obtain ⟨d,hd,hσd,hds⟩ := hs
    obtain ⟨e,he',hτe,hes⟩ := ha
    let R := perm k σ g
    let S := perm k τ g
    let Q := (a g).val * S
    have step (t : G) : ∃ y : G, y.val = R*t.val*R⁻¹ ∧ (f y).val * Q = Q * (f t).val := by
      obtain ⟨z,hz,ez⟩ := hσ g t.val t.property
      let y : G := ⟨z,hz⟩
      refine ⟨y,Units.ext (ez.trans (permActD σ g _).symm),Units.ext ?_⟩
      change (f y).val.val * ((a g).val.val * S.val) = (a g).val.val * S.val * (f t).val.val
      have eq : act (τ g) (f t).val.val = S.val * (f t).val.val * S.inv := (permActD τ g _).symm
      rw [← mul_assoc, he _ _ ez,eq,mul_assoc,mul_assoc _ S.inv,S.inv_val,mul_one,mul_assoc]
    have hr : R^(d*e) = 1 := by
      rw [pow_mul, show R^d = 1 from by
        dsimp [R]; rw [← map_pow, perm,MonoidHom.comp_apply,hσd,map_one], one_pow]
    have hτ : τ (g^(d*e)) = 1 := by
      rw [Nat.mul_comm,pow_mul,map_pow,hτe,one_pow]
    obtain ⟨t,ht,hprod,hcomm⟩ := crossPowers G H f R Q step s (d*e) hr
    have htss : Module.End.IsSemisimple t.val.val.toLin' := by
      rw [ht,pow_mul]
      apply ssnat
      rw [← rangePowerD σ g s.val d hσd]
      exact (diag_iff _).mp hds
    have hqss : Module.End.IsSemisimple (Q^(d*e)).val.toLin' := by
      rw [Nat.mul_comm,pow_mul]
      apply ssnat
      rw [← rangePowerD τ g (a g).val e hτe]
      exact (diag_iff _).mp hes
    refine ⟨d*e,Nat.mul_pos hd he',hτ,?_⟩
    apply (diag_iff _).mpr
    rw [show ((List.range (d*e)).map fun i => act (τ (g^i)) (f s * a g).val.val).prod =
          (((f s * a g).val * S)^(d*e)).val from rangePowerD τ g (f s * a g).val _ hτ]
    change Module.End.IsSemisimple (((f s).val * (a g).val * S)^(d*e)).val.toLin'
    rw [mul_assoc, show (a g).val * S = Q from rfl, hprod]
    exact ss_mul _ _ (hcomm t) (hsemi t htss) hqss
  · obtain ⟨z,hz,ez⟩ := hσ g u.val u.property
    let y : G := ⟨z,hz⟩
    have e : u*s = s*y := by
      apply Subtype.ext
      apply Units.ext
      change u.val.val*s.val.val = s.val.val*z.val
      rw [ez,hc]
    have h : f u * f s = f s * f y := by rw [← map_mul,← map_mul,e]
    have hh := congrArg (fun t : H => t.val.val) h
    change (f u).val.val * (f s).val.val = (f s).val.val * (f y).val.val at hh
    change (f u).val.val * ((f s).val.val * (a g).val.val) =
        ((f s).val.val * (a g).val.val) * act (τ g) (f u).val.val
    rw [← mul_assoc,hh,mul_assoc,he u y ez,mul_assoc]

#print axioms pushJordan
end LiuGlobalTransfer.Dual

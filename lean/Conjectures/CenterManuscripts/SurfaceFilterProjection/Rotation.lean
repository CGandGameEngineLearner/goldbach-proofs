import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.WordK

namespace SFP
noncomputable section
open Filter Topology Finset Polynomial SurfaceCore SurfaceCore.Cfg Chart
open SFB SurfaceDigitLength

variable (G : Cfg) (h : G.Ok (fun _ => True))

def nuState (w : List (Fin 3)) (t : ℤ) (M : ℕ) : State M :=
  fun i => (((G.nu w i).eval t : ℤ) : ZMod M)

include h in
lemma nuState_eq (w v : List (Fin 3)) (t : ℤ) (M : ℕ) :
    nuState G w t M = nuState G v t M ↔
      modPt ((G.S.eval t).natAbs*M) ((env G.data t).v w) =
      modPt ((G.S.eval t).natAbs*M) ((env G.data t).v v) := by
  have hs : 0 < G.S.eval t := (Cfg.good h).S_pos t
  have he (w : List (Fin 3)) (i : Fin 3) : (env G.data t).v w i =
      (![G.α,G.β,G.γ] i).eval t + G.S.eval t * (G.nu w i).eval t := by
    change orbAt G.data w t i = _
    rw [orbAt,← SurfaceDigitLength.orb_eval,lift_orb h,eval_add,eval_mul]
  rw [funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  simp only [nuState,modPt,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,he]
  rw [Nat.cast_mul,Int.natCast_natAbs,abs_of_pos hs,add_sub_add_left_eq_sub,← mul_sub,
    mul_dvd_mul_iff_left hs.ne']

include h in
lemma rotation (a u : List (Fin 3)) (i j : Fin 3) (n r : ℕ) (t : ℤ) (M : ℕ)
    (hm : 0 < M) (hr : (n:ℤ) ≡ r [ZMOD ((M^3).factorial:ℤ)]) (k : Fin 3) :
    (G.nu (a ++ alt i j (2*n) ++ u) k).eval t ≡
      (G.nu (a ++ alt i j (2*r) ++ u) k).eval t [ZMOD M] := by
  let F := env G.data t
  let m := (G.S.eval t).natAbs*M
  let p := modPt m (F.v u)
  have : NeZero M := ⟨hm.ne'⟩
  obtain ⟨b,c,hbc,hc,he⟩ := collide (M^3) le_rfl
    (fun d => nuState G (alt i j d ++ u) t M)
  have hh := (nuState_eq G h _ _ t M).mp he
  rw [E.mod_app,E.mod_app] at hh
  let d := c-b
  have hloop : F.mv (alt i j d) p = p := by
    apply F.mv_inj (alt i j b)
    rw [← E.mv_app,← alt_add,show b+d=c by unfold d;omega]
    exact hh.symm
  have hx (x y : ℕ) : F.mv (alt i j (x+d*y)) p = F.mv (alt i j x) p := by
    induction y with
    | zero => simp
    | succ y ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,alt_add,E.mv_app,hloop]
      exact ih
  have reduce (x : ℕ) : F.mv (alt i j (x % d)) p = F.mv (alt i j x) p := by
    rw [← hx (x % d) (x/d),Nat.mod_add_div]
  have hd : d ∣ (M^3).factorial := Nat.dvd_factorial (by unfold d;omega) (by unfold d;omega)
  rw [Int.natCast_modEq_iff] at hr
  have hrem : (2*n) % d=(2*r) % d := (hr.of_dvd hd).mul_left 2
  have hfin : nuState G (a++alt i j (2*n)++u) t M = nuState G (a++alt i j (2*r)++u) t M := by
    apply (nuState_eq G h _ _ t M).mpr
    rw [List.append_assoc,List.append_assoc,E.mod_app,E.mod_app,E.mod_app,E.mod_app]
    exact congrArg (F.mv a) ((reduce _).symm.trans ((congrArg (fun x => F.mv (alt i j x) p) hrem).trans (reduce _)))
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun hfin k)

end
end SFP

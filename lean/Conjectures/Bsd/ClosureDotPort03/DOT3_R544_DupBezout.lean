import Mathlib.Tactic
namespace Conjectures.Bsd.SeedEcTower.DupBezoutR544
variable {R : Type*} [CommRing R]

def num (a b X U : R) : R := (X^2-a*U^2)^2-8*b*X*U^3
def den (a b X U : R) : R := 4*U*(X^3+a*X*U^2+b*U^3)
def discr (a b : R) : R := 4*a^3+27*b^2
def cA (a b X U : R) : R := 4*a^2*U^2+6*a*X^2-9*b*X*U
def cB (a b X U : R) : R := -(9*(2*a*X-3*b*U))
def rr (a X U : R) : R := 3*X^2+a*U^2
def gg (a b X U : R) : R := X^3+a*X*U^2+b*U^3
def cH (a b X U : R) : R := 2*a*X^2+8*b*X*U-a^2*U^2
def cAU (a b X U : R) : R := 4*U*(cA a b X U)^2
def cBU (a b X U : R) : R :=
  8*X*(cA a b X U)^2+2*cA a b X U*cB a b X U*rr a X U+
    (cB a b X U)^2*gg a b X U
def geom5 (T L : R) : R := T^4+T^3*L+T^2*L^2+T*L^3+L^4
def cAX (a b X U : R) : R :=
  4*(discr a b)^2*geom5 (X^4) (U^2*cH a b X U)+U*(cH a b X U)^5*cAU a b X U
def cBX (a b X U : R) : R := U*(cH a b X U)^5*cBU a b X U

private theorem certU_aux (A B r g N D Δ X U : R)
    (hΔ : Δ*U^4=A*r+B*g) (hr : r^2=N+8*X*g) (hD : D=4*U*g) :
    4*Δ^2*U^9=(4*U*A^2)*N+(8*X*A^2+2*A*B*r+B^2*g)*D := by
  calc
    _ = 4*U*(Δ*U^4)^2 := by ring
    _ = 4*U*(A*r+B*g)^2 := by rw [hΔ]
    _ = 4*U*A^2*r^2+4*U*(2*A*B*r+B^2*g)*g := by ring
    _ = _ := by rw [hr,hD]; ring

theorem certU (a b X U : R) :
    4*(discr a b)^2*U^9=cAU a b X U*num a b X U+cBU a b X U*den a b X U := by
  unfold cAU cBU
  exact certU_aux (cA a b X U) (cB a b X U) (rr a X U) (gg a b X U)
    (num a b X U) (den a b X U) (discr a b) X U
    (by unfold discr cA cB rr gg; ring)
    (by unfold rr num gg; ring)
    rfl

private theorem pow20_aux (X U H N : R) (h : X^4=N+U^2*H) :
    X^20=N*geom5 (X^4) (U^2*H)+U^10*H^5 := by
  let L := U^2*H
  have he : X^4-L=N := by dsimp [L]; rw [h]; ring
  calc
    X^20 = (X^4-L)*geom5 (X^4) L+L^5 := by unfold geom5; ring
    _ = N*geom5 (X^4) (U^2*H)+U^10*H^5 := by rw [he]; dsimp [L]; ring

private theorem certX_aux (Δ X U H N D AU BU : R)
    (h : X^4=N+U^2*H) (hU : 4*Δ^2*U^9=AU*N+BU*D) :
    4*Δ^2*X^20=(4*Δ^2*geom5 (X^4) (U^2*H)+U*H^5*AU)*N+(U*H^5*BU)*D := by
  calc
    _ = 4*Δ^2*N*geom5 (X^4) (U^2*H)+(U*H^5)*(4*Δ^2*U^9) := by rw [pow20_aux X U H N h]; ring
    _ = _ := by rw [hU]; ring

theorem certX (a b X U : R) :
    4*(discr a b)^2*X^20=cAX a b X U*num a b X U+cBX a b X U*den a b X U := by
  unfold cAX cBX
  exact certX_aux (discr a b) X U (cH a b X U) (num a b X U) (den a b X U)
    (cAU a b X U) (cBU a b X U) (by unfold num cH; ring) (certU a b X U)
end Conjectures.Bsd.SeedEcTower.DupBezoutR544

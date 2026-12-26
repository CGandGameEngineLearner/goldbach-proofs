import Conjectures.Goldbach.SurplusAffineHingeMove.HClosing
import Conjectures.Goldbach.SurplusAffineHingeMove.HMiddle
namespace NianAffineMove
theorem conclude (inv : InvInput) (sin : SinInput) (sv : HSieveLaw) (sm : SampleLaw) :
    OuterLaw :=
  finish_outer inv (middle inv sin sm) sv
end NianAffineMove

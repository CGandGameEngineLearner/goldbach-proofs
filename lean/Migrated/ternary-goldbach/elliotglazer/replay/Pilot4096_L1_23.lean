module
public import LadderCheck
public import Pilot4096_L0_23
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2944 : Covers 99999705330710740997 99999707020638544897 := ranges rs2944 99999706920310013953 (prime_of_thm2B (R := 23841788034513) (k := 5144014) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2960 : Covers 99999703739517632517 99999705431039271937 := ranges rs2960 99999705330710740993 (prime_of_thm2B (R := 23841787655523) (k := 4765024) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2976 : Covers 99999702141320036357 99999703839846163457 := ranges rs2976 99999703739517632513 (prime_of_thm2B (R := 23841787276153) (k := 4385654) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2992 : Covers 99999700545051820037 99999702241648567297 := ranges rs2992 99999702141320036353 (prime_of_thm2B (R := 23841786895113) (k := 4004614) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3008 : Covers 99999698950419382277 99999700645380350977 := ranges rs3008 99999700545051820033 (prime_of_thm2B (R := 23841786514533) (k := 3624033) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3024 : Covers 99999697355325571077 99999699050747913217 := ranges rs3024 99999698950419382273 (prime_of_thm2B (R := 23841786134343) (k := 3243843) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3040 : Covers 99999695760525361157 99999697455654102017 := ranges rs3040 99999697355325571073 (prime_of_thm2B (R := 23841785754043) (k := 2863543) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3056 : Covers 99999694166186524677 99999695860853892097 := ranges rs3056 99999695760525361153 (prime_of_thm2B (R := 23841785373813) (k := 2483312) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096

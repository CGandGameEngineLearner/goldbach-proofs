import Power10Joined
import TernaryGoldbach.Statement

theorem binaryGoldbachThroughTenBillion :
    TernaryGoldbach.BinaryGoldbachUpTo (10^10) :=
  SmallGoldbach.Power10.binaryGoldbachUpTo

#print axioms binaryGoldbachThroughTenBillion

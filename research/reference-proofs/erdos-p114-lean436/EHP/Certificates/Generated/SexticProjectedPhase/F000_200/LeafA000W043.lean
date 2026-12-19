module

public import EHP.Certificates.Generated.SexticProjectedPhase.F000_200.RowsA000W043I224
public import EHP.Certificates.Generated.SexticProjectedPhase.F000_200.RowsA000W043I240
public import EHP.Certificates.Generated.SexticProjectedPhase.F000_200.MassA000W043I24
public import EHP.Certificates.Generated.SexticProjectedPhase.F000_200.MassA000W043I28

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

private theorem rowsA000W043B000T032 : Rows grid tA000W043 0 43 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA000W043I000 blockA000W043I016

private theorem rowsA000W043B032T064 : Rows grid tA000W043 0 43 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA000W043I032 blockA000W043I048

private theorem rowsA000W043B064T096 : Rows grid tA000W043 0 43 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA000W043I064 blockA000W043I080

private theorem rowsA000W043B096T128 : Rows grid tA000W043 0 43 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA000W043I096 blockA000W043I112

private theorem rowsA000W043B128T160 : Rows grid tA000W043 0 43 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA000W043I128 blockA000W043I144

private theorem rowsA000W043B160T192 : Rows grid tA000W043 0 43 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA000W043I160 blockA000W043I176

private theorem rowsA000W043B192T224 : Rows grid tA000W043 0 43 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA000W043I192 blockA000W043I208

private theorem rowsA000W043B224T256 : Rows grid tA000W043 0 43 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA000W043I224 blockA000W043I240

private theorem rowsA000W043B000T064 : Rows grid tA000W043 0 43 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA000W043B000T032 rowsA000W043B032T064

private theorem rowsA000W043B064T128 : Rows grid tA000W043 0 43 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA000W043B064T096 rowsA000W043B096T128

private theorem rowsA000W043B128T192 : Rows grid tA000W043 0 43 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA000W043B128T160 rowsA000W043B160T192

private theorem rowsA000W043B192T256 : Rows grid tA000W043 0 43 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA000W043B192T224 rowsA000W043B224T256

private theorem rowsA000W043B000T128 : Rows grid tA000W043 0 43 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA000W043B000T064 rowsA000W043B064T128

private theorem rowsA000W043B128T256 : Rows grid tA000W043 0 43 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA000W043B128T192 rowsA000W043B192T256

theorem rowsA000W043 : Rows grid tA000W043 0 43 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA000W043B000T128 rowsA000W043B128T256

private theorem allMassA000W043 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA000W043 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA000W043I00
  · exact massA000W043I01
  · exact massA000W043I02
  · exact massA000W043I03
  · exact massA000W043I04
  · exact massA000W043I05
  · exact massA000W043I06
  · exact massA000W043I07
  · exact massA000W043I08
  · exact massA000W043I09
  · exact massA000W043I10
  · exact massA000W043I11
  · exact massA000W043I12
  · exact massA000W043I13
  · exact massA000W043I14
  · exact massA000W043I15
  · exact massA000W043I16
  · exact massA000W043I17
  · exact massA000W043I18
  · exact massA000W043I19
  · exact massA000W043I20
  · exact massA000W043I21
  · exact massA000W043I22
  · exact massA000W043I23
  · exact massA000W043I24
  · exact massA000W043I25
  · exact massA000W043I26
  · exact massA000W043I27
  · exact massA000W043I28
  · exact massA000W043I29
  · exact massA000W043I30
  · exact massA000W043I31

theorem leafA000W043 : Covered grid 7615 0 43 :=
  .leaf 0 43 (by decide) tA000W043 (by decide) (by decide) rowsA000W043
    32 8 (by decide) (by decide) allMassA000W043

end EHP.Certificates.SexticProjectedPhase.F000_200

import LeapsInBounds.Proofs.Ramsey79.N.Chunks00
import LeapsInBounds.Proofs.Ramsey79.N.Chunks01

/-!
# Ramsey79.N.Chain — Joining the Chunks: No Independent Set of Size 8 Among the Non-neighbors of `0`
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace LeapsInBounds.Proofs.Ramsey79.N

open LeapsInBounds.Proofs.Ramsey513

theorem smR_6 : NoCliqueM4 rowR4 7 mR_6 := tlR
theorem smR_5 : NoCliqueM4 rowR4 7 mR_5 := chR cR_4 smR_6
theorem smR_4 : NoCliqueM4 rowR4 7 mR_4 := chR cR_3 smR_5
theorem smR_3 : NoCliqueM4 rowR4 7 mR_3 := chR cR_2 smR_4
theorem smR_2 : NoCliqueM4 rowR4 7 mR_2 := chR cR_1 smR_3
theorem smR_1 : NoCliqueM4 rowR4 7 mR_1 := chR cR_0 smR_2
theorem smR_11 : NoCliqueM4 rowR4 7 mR_11 := tlR
theorem smR_10 : NoCliqueM4 rowR4 7 mR_10 := chR cR_7 smR_11
theorem smR_9 : NoCliqueM4 rowR4 7 mR_9 := chR cR_6 smR_10
theorem smR_15 : NoCliqueM4 rowR4 7 mR_15 := tlR
theorem smR_14 : NoCliqueM4 rowR4 7 mR_14 := chR cR_9 smR_15
theorem smR_13 : NoCliqueM4 rowR4 7 mR_13 := chR cR_8 smR_14
theorem smR_21 : NoCliqueM4 rowR4 7 mR_21 := tlR
theorem smR_20 : NoCliqueM4 rowR4 7 mR_20 := chR cR_13 smR_21
theorem smR_19 : NoCliqueM4 rowR4 7 mR_19 := chR cR_12 smR_20
theorem smR_26 : NoCliqueM4 rowR4 7 mR_26 := tlR
theorem smR_25 : NoCliqueM4 rowR4 7 mR_25 := chR cR_16 smR_26
theorem smR_24 : NoCliqueM4 rowR4 7 mR_24 := chR cR_15 smR_25
theorem smR_32 : NoCliqueM4 rowR4 7 mR_32 := tlR
theorem smR_31 : NoCliqueM4 rowR4 7 mR_31 := chR cR_20 smR_32
theorem smR_30 : NoCliqueM4 rowR4 7 mR_30 := chR cR_19 smR_31
theorem smR_36 : NoCliqueM4 rowR4 7 mR_36 := tlR
theorem smR_35 : NoCliqueM4 rowR4 7 mR_35 := chR cR_22 smR_36
theorem smR_34 : NoCliqueM4 rowR4 7 mR_34 := chR cR_21 smR_35
theorem smR_41 : NoCliqueM4 rowR4 7 mR_41 := tlR
theorem smR_40 : NoCliqueM4 rowR4 7 mR_40 := chR cR_25 smR_41
theorem smR_39 : NoCliqueM4 rowR4 7 mR_39 := chR cR_24 smR_40
theorem smR_46 : NoCliqueM4 rowR4 7 mR_46 := tlR
theorem smR_45 : NoCliqueM4 rowR4 7 mR_45 := chR cR_28 smR_46
theorem smR_44 : NoCliqueM4 rowR4 7 mR_44 := chR cR_27 smR_45
theorem smR_76 : NoCliqueM4 rowR4 8 mR_76 := tlR
theorem smR_75 : NoCliqueM4 rowR4 8 mR_75 := chR cR_57 smR_76
theorem smR_74 : NoCliqueM4 rowR4 8 mR_74 := chR cR_56 smR_75
theorem smR_73 : NoCliqueM4 rowR4 8 mR_73 := chR cR_55 smR_74
theorem smR_72 : NoCliqueM4 rowR4 8 mR_72 := chR cR_54 smR_73
theorem smR_71 : NoCliqueM4 rowR4 8 mR_71 := chR cR_53 smR_72
theorem smR_70 : NoCliqueM4 rowR4 8 mR_70 := chR cR_52 smR_71
theorem smR_69 : NoCliqueM4 rowR4 8 mR_69 := chR cR_51 smR_70
theorem smR_68 : NoCliqueM4 rowR4 8 mR_68 := chR cR_50 smR_69
theorem smR_67 : NoCliqueM4 rowR4 8 mR_67 := chR cR_49 smR_68
theorem smR_66 : NoCliqueM4 rowR4 8 mR_66 := chR cR_48 smR_67
theorem smR_65 : NoCliqueM4 rowR4 8 mR_65 := chR cR_47 smR_66
theorem smR_64 : NoCliqueM4 rowR4 8 mR_64 := chR cR_46 smR_65
theorem smR_63 : NoCliqueM4 rowR4 8 mR_63 := chR cR_45 smR_64
theorem smR_62 : NoCliqueM4 rowR4 8 mR_62 := chR cR_44 smR_63
theorem smR_61 : NoCliqueM4 rowR4 8 mR_61 := chR cR_43 smR_62
theorem smR_60 : NoCliqueM4 rowR4 8 mR_60 := chR cR_42 smR_61
theorem smR_59 : NoCliqueM4 rowR4 8 mR_59 := chR cR_41 smR_60
theorem smR_58 : NoCliqueM4 rowR4 8 mR_58 := chR cR_40 smR_59
theorem smR_57 : NoCliqueM4 rowR4 8 mR_57 := chR cR_39 smR_58
theorem smR_56 : NoCliqueM4 rowR4 8 mR_56 := chR cR_38 smR_57
theorem smR_55 : NoCliqueM4 rowR4 8 mR_55 := chR cR_37 smR_56
theorem smR_54 : NoCliqueM4 rowR4 8 mR_54 := chR cR_36 smR_55
theorem smR_53 : NoCliqueM4 rowR4 8 mR_53 := chR cR_35 smR_54
theorem smR_52 : NoCliqueM4 rowR4 8 mR_52 := chR cR_34 smR_53
theorem smR_51 : NoCliqueM4 rowR4 8 mR_51 := chR cR_33 smR_52
theorem smR_50 : NoCliqueM4 rowR4 8 mR_50 := chR cR_32 smR_51
theorem smR_49 : NoCliqueM4 rowR4 8 mR_49 := chR cR_31 smR_50
theorem smR_48 : NoCliqueM4 rowR4 8 mR_48 := chR cR_30 smR_49
theorem smR_47 : NoCliqueM4 rowR4 8 mR_47 := chR cR_29 smR_48
theorem smR_43 : NoCliqueM4 rowR4 8 mR_43 := bgR 1 19 smR_44 smR_47
theorem smR_42 : NoCliqueM4 rowR4 8 mR_42 := chR cR_26 smR_43
theorem smR_38 : NoCliqueM4 rowR4 8 mR_38 := bgR 1 21 smR_39 smR_42
theorem smR_37 : NoCliqueM4 rowR4 8 mR_37 := chR cR_23 smR_38
theorem smR_33 : NoCliqueM4 rowR4 8 mR_33 := bgR 1 23 smR_34 smR_37
theorem smR_29 : NoCliqueM4 rowR4 8 mR_29 := bgR 1 24 smR_30 smR_33
theorem smR_28 : NoCliqueM4 rowR4 8 mR_28 := chR cR_18 smR_29
theorem smR_27 : NoCliqueM4 rowR4 8 mR_27 := chR cR_17 smR_28
theorem smR_23 : NoCliqueM4 rowR4 8 mR_23 := bgR 1 29 smR_24 smR_27
theorem smR_22 : NoCliqueM4 rowR4 8 mR_22 := chR cR_14 smR_23
theorem smR_18 : NoCliqueM4 rowR4 8 mR_18 := bgR 1 31 smR_19 smR_22
theorem smR_17 : NoCliqueM4 rowR4 8 mR_17 := chR cR_11 smR_18
theorem smR_16 : NoCliqueM4 rowR4 8 mR_16 := chR cR_10 smR_17
theorem smR_12 : NoCliqueM4 rowR4 8 mR_12 := bgR 1 37 smR_13 smR_16
theorem smR_8 : NoCliqueM4 rowR4 8 mR_8 := bgR 1 41 smR_9 smR_12
theorem smR_7 : NoCliqueM4 rowR4 8 mR_7 := chR cR_5 smR_8
theorem smR_0 : NoCliqueM4 rowR4 8 mR_0 := bgR 1 43 smR_1 smR_7
theorem noCliqueR : NoCliqueM4 rowR4 8 full := smR_0

end LeapsInBounds.Proofs.Ramsey79.N

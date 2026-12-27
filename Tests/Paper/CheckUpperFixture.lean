import Tests.Paper.UpperDependencyFixture
import Tests.Paper.DependencyGuard

set_option maxHeartbeats 20000000 in
/-- error: paper proof reaches GaugeMask.endpoint -/
#guard_msgs in
run_cmd PaperDependency.check ``PaperDependency.Fixture.upper

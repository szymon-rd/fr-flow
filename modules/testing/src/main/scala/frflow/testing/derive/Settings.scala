package frflow.testing.derive

/** From which seed a check's searches (`search.Witnesses`, `search.StepRefutation`) draw their values: the
  * checker's configuration (`project.Config`), since it says how a check runs, not what the model states.
  */
final case class Settings(seed: Seed)

object Settings:
  /** Seed 1. */
  val default: Settings = Settings(Seed(1))

  /** `settings` with the seed `check` is given (`FRFLOW_SEED`): a number, or `fresh` (the run's own, `fresh`);
    * anything else keeps the settings' seed.
    */
  def withSeed(settings: Settings, written: Option[String], fresh: Seed): Settings = written.map(_.trim) match
    case Some("fresh")                       => settings.copy(seed = fresh)
    case Some(s) if s.toLongOption.isDefined => settings.copy(seed = Seed(s.toLong))
    case _                                   => settings

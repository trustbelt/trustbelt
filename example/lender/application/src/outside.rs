//! The lender's outside: the world and every system that carries out a request, held together, and
//! the table that says who carries out each request and what comes back (`Outside::hand`).
//!
//! A system returns only what it said, never a key: the key of what is said in answer is taken
//! from the request. So the KYC provider's answer to `AskKyc(7)` is recorded on application 7 and
//! on no other, which `answers_to` states and `hand` is proved to keep.

use crate::said::{AnsweredAtOnce, RecordingKyc, RecordingScore};
use crate::systems::{Answering, Clock, CreditBureau, KycProvider, Notices, Payments, Taking};
use crate::world::LenderWorld;
use lender_domain::context::{Actor, Lender, Request};
use trustbelt_domain::application::{Asked, Outside};
use trustbelt_domain::work::Working;
use vstd::prelude::*;

verus! {

/// The world and the systems outside the lender: `Wd` the world, `Kp` the KYC provider, `Cb` the
/// credit bureau, `Ck` the clock, `Nt` the notices and `Py` the payments.
pub struct LenderOutside<Wd, Kp, Cb, Ck, Nt, Py> {
    pub world: Wd,
    pub kyc: Kp,
    pub bureau: Cb,
    pub clock: Ck,
    pub notices: Nt,
    pub payments: Py,
}

/// Who carries out each request of the lender, and what comes back.
///
/// - `AskKyc` goes to the KYC provider and `AskBureau` to the credit bureau. An answer at once is
///   what the lender's own system says (`System`), for the application the request names, with
///   the day and the wait read of the world when it came; one that comes later is sent in answer
///   to the place (`Lending::kyc_answered`, `Lending::bureau_answered`).
/// - `AskUnderwriter` is taken at once: the underwriters' queue is a read of the applications that
///   wait for a decision, which this crate does not build, and an underwriter sends `Decide`.
/// - `WakeOn` goes to the clock, which answers nothing at once: on the day, `Expire` is sent in
///   answer to the place (`Lending::woken`).
/// - `TellApplicant` and `TellBorrower` go to the notices, and `PayOut` to the payments: each is
///   taken or not, and nothing comes back.
impl<
    W: Working<Context = Lender>,
    Wd: LenderWorld,
    Kp: KycProvider,
    Cb: CreditBureau,
    Ck: Clock,
    Nt: Notices,
    Py: Payments,
> Outside<W> for LenderOutside<Wd, Kp, Cb, Ck, Nt, Py> {
    type Answer = AnsweredAtOnce;

    /// What answers each request of the lender at once: the KYC provider's answer about the
    /// application `AskKyc` names, and the bureau's about the application `AskBureau` names, each
    /// said by the lender's own system; every other request is answered by nothing at once.
    open spec fn answers_to(request: Request, by: Actor, said: AnsweredAtOnce) -> bool {
        match request {
            Request::AskKyc(application) => by == Actor::System && (
            said matches AnsweredAtOnce::Kyc(recording) && recording.application == application),
            Request::AskBureau(application) => by == Actor::System && (
            said matches AnsweredAtOnce::Score(recording) && recording.application == application),
            Request::AskUnderwriter(..) => false,
            Request::WakeOn(..) => false,
            Request::TellApplicant(..) => false,
            Request::PayOut(..) => false,
            Request::TellBorrower(..) => false,
        }
    }

    fn hand(&mut self, place: u64, request: &Request) -> Asked<Actor, AnsweredAtOnce> {
        match *request {
            Request::AskKyc(application) => match self.kyc.check_documents(place, application) {
                Answering::Answered(answer) => Asked::Answered {
                    by: Actor::System,
                    said: AnsweredAtOnce::Kyc(
                        RecordingKyc {
                            application,
                            answer,
                            today: self.world.today(),
                            wait: self.world.wait_after_kyc(),
                        },
                    ),
                },
                Answering::Taken => Asked::Taken,
                Answering::NotNow => Asked::NotNow,
            },
            Request::AskBureau(application) => match self.bureau.score(place, application) {
                Answering::Answered(answer) => Asked::Answered {
                    by: Actor::System,
                    said: AnsweredAtOnce::Score(
                        RecordingScore {
                            application,
                            answer,
                            offer_from: self.world.offer_from(),
                            refer_from: self.world.refer_from(),
                            today: self.world.today(),
                            wait: self.world.wait_after_score(),
                        },
                    ),
                },
                Answering::Taken => Asked::Taken,
                Answering::NotNow => Asked::NotNow,
            },
            Request::AskUnderwriter(..) => Asked::Taken,
            Request::WakeOn(application, day) => taken(self.clock.wake_on(place, application, day)),
            Request::TellApplicant(application, notice) => taken(
                self.notices.tell_applicant(place, application, notice),
            ),
            Request::PayOut(loan, amount) => taken(self.payments.pay_out(place, loan, amount)),
            Request::TellBorrower(loan, notice) => taken(
                self.notices.tell_borrower(place, loan, notice),
            ),
        }
    }
}

/// What a system that only takes did, as the frame hears it: never an answer.
fn taken(took: Taking) -> (asked: Asked<Actor, AnsweredAtOnce>)
    ensures
        !(asked is Answered),
{
    match took {
        Taking::Taken => Asked::Taken,
        Taking::NotNow => Asked::NotNow,
    }
}

} // verus!

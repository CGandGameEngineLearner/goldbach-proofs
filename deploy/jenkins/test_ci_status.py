import sqlite3
import unittest
from contextlib import closing

from ci_status import proof_counts


class StatusCountsTest(unittest.TestCase):
    def test_waiting_active_and_publication_retries_are_counted_once(self):
        db = self.enterContext(closing(sqlite3.connect(":memory:")))
        db.executescript("""
            CREATE TABLE ci_jobs (id INTEGER PRIMARY KEY, kind, pr);
            CREATE TABLE jenkins_dispatches (job_id INTEGER PRIMARY KEY, result);
            CREATE TABLE active_formal_jobs (job_id INTEGER PRIMARY KEY, heartbeat_at);
            CREATE TABLE desk_runs (job_id INTEGER PRIMARY KEY, run_id);
            CREATE TABLE desk_outbox (run, attempt, delivered, payload);
            CREATE TABLE proof_merges (job_id INTEGER PRIMARY KEY, state);
            INSERT INTO ci_jobs VALUES (1,'authoritative',1), (2,'authoritative',0),
                (3,'authoritative',3), (4,'authoritative',0), (5,'authoritative',0),
                (6,'authoritative',0), (7,'authoritative',0), (8,'advisory',8),
                (9,'authoritative',0), (10,'authoritative',0);
            INSERT INTO active_formal_jobs VALUES (3,990), (4,10);
            INSERT INTO jenkins_dispatches VALUES (3,NULL), (4,NULL), (5,'SUCCESS'),
                (6,'SUCCESS'), (7,'SUCCESS'), (8,NULL), (9,'SUCCESS'), (10,'FAILURE');
            INSERT INTO desk_runs SELECT id,id FROM ci_jobs WHERE id>=5;
            INSERT INTO desk_outbox SELECT run_id,1,run_id<>9,'{"verdict":"ACCEPTED"}' FROM desk_runs;
            INSERT INTO proof_merges VALUES (6,'retry'), (7,'merged');
        """)
        self.assertEqual(proof_counts(db, now=1000, first_formal=2, first_production=1),
                         dict(waiting=2, running=1, pending=2, retrying=1))
